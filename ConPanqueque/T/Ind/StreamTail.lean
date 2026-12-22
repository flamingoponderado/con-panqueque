import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.Ind.StreamChk
import ConPanqueque.T.Ind.EnvRules
import ConPanqueque.T.Ind.StreamRules2
import ConPanqueque.T.Ind.StreamNested

/-!
# The stream's recursor records against the generated family (any recursor count, unnested)

`sqk`: every record's K flag against the generated recursor's (`streamKCheck`; a major outside the block hangs).
`sqr`: every record against its generated recursor (`streamRecsCheck`): the rules' shape, the types (hash-consed
equal, else hang), the rules.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem ctorsRep_len {C : Ctx} {H : List (BitVec 64)} {o : Nat} {cs : List (IConstantVal × Nat)}
    (h : CtorsRep C H o cs) : 2 * cs.length ≤ H.length := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · omega
  · obtain ⟨oc, h1, -⟩ := h.2 (cs.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp h1).1; omega

theorem rulesE_len {C : Ctx} {H : List (BitVec 64)} {w : BitVec 64} {rs : List IRecRule}
    (h : RulesE C.HB H w rs) : ∃ orl, w = cellA C orl ∧ H[orl]? = some (BitVec.ofNat 64 rs.length) ∧
      (∀ i (hi : i < rs.length), ∃ q, H[orl + 1 + i]? = some (cellA C q) ∧ RuleE C.HB H q rs[i]) := by
  obtain ⟨orl, rfl, h0, h1⟩ := h
  exact ⟨orl, rfl, h0, h1⟩

/-! ## The K flags -/

def sqkOr := ofString "sqk_or"
def sqkR := ofString "sqk_r"
def sqkI := ofString "sqk_i"
def sqkN := ofString "sqk_n"
def sqkSh := ofString "sqk_sh"
def sqkRr := ofString "sqk_rr"
def sqkT := ofString "sqk_t"
def sqkOm := ofString "sqk_om"
def sqkMw := ofString "sqk_mw"
def sqkOq := ofString "sqk_oq"
def sqkNc := ofString "sqk_nc"
def sqkB := ofString "sqk_b"
def sqkKi := ofString "sqk_ki"
def sqkX := ofString "sqk_x"
def sqkFg := ofString "sqk_fg"
def sqkLg := ofString "sqk_lg"
def sqkRl := ofString "sqk_rl"
def sqkNr := ofString "sqk_nr"
def fSqk := ofString "streamKChecks"

def sqkParams : List MlS := [sqkOr, sqkR, sqkI, sqkN, sqkSh]
def sqkLocals : List MlS := [sqkRr, sqkT, sqkOm, sqkMw, sqkOq, sqkNc, sqkB, sqkKi, sqkX,
  sqkFg, sqkLg, sqkRl, sqkNr]

/-- The record's K flag against `sqkB`, then the rest. -/
def sqkTail : ProgHOL 64 :=
  .seq (.assign .local sqkKi (.load .one (.op .add [vv sqkRr, .const 40])))
  (.ite (.cmp .equal (vv sqkB) (vv sqkKi))
    (.seq (.call (some (some (.local, sqkX), none)) fSqk
        [vv sqkOr, vv sqkR, .op .add [vv sqkI, .const 1], vv sqkN, vv sqkSh])
      (.return (.const 0)))
    hang)

def sqkBody : ProgHOL 64 := prologue sqkLocals
  (.ite (.cmp .lower (vv sqkI) (vv sqkN))
    (.seq (.assign .local sqkRr (.load .one (.op .add [vv sqkOr, .op .add [.panop .mul [vv sqkI, .const 8], .const 8]])))
    (.seq (.assign .local sqkT (.load .one (.op .add [vv sqkR, .op .add [.panop .mul [vv sqkI, .const 8], .const 8]])))
    (.seq (.assign .local sqkOm (.load .one (.op .add [vv sqkT, .const 16])))
    (.seq (.assign .local sqkMw (.load .one (.op .add [vv sqkOm, .const 16])))
    (.seq (.assign .local sqkOq (.load .one (.op .add [vv sqkOm, .const 8])))
    (.seq (.assign .local sqkNc (.load .one (vv sqkOq)))
    (.ite (.cmp .lower (vv sqkNc) (.const (BitVec.ofNat 64 (2 ^ 58))))
      (.seq (.assign .local sqkFg (.load .one (.op .add [vv sqkSh, .const 56])))
      (.seq (.assign .local sqkLg (.load .one (.op .add [vv sqkSh, .const 40])))
      (.seq (.assign .local sqkRl (.load .one (.op .add [vv sqkRr, .const 32])))
      (.seq (.assign .local sqkNr (.load .one (vv sqkRl)))
      (.ite (.op .and [nrlE (vv sqkFg) (vv sqkLg), .cmp .notEqual (vv sqkNr) (.const 0)]) hang
      (.ite (.cmp .equal (vv sqkMw) (.const 0))
        (.seq (.assign .local sqkB (.const 0)) sqkTail)
        (.seq (.call (some (some (.local, sqkB), none)) fKexp [vv sqkSh, vv sqkOq]) sqkTail)))))))
      hang)))))))
    (.return (.const 0)))

structure SQKCodes (C : Ctx) : Prop where
  fga : C.code.lookup fFga = some (fgaParams.map (fun p => (p, ShapeHOL.one)), fgaBody, .one)
  kx : C.code.lookup fKexp = some (kxParams.map (fun p => (p, ShapeHOL.one)), kxBody, .one)
  self : C.code.lookup fSqk = some (sqkParams.map (fun p => (p, ShapeHOL.one)), sqkBody, .one)

/-- What the K loop learnt of a generated recursor: a bounded constructor count. -/
def OutOK (t : IConstantVal × TargetMajor × List EIdx) : Prop :=
  t.2.1.ctors.length < 2 ^ 58

section
variable {σ : Type}

def PostSQK (C : Ctx) (p : BlockShape) (s : AState) (rcs : List RecShape)
    (out : List (IConstantVal × TargetMajor × List EIdx)) (_ : Unit) (_ : BitVec 64)
    (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ SR C s' st ∧ (∀ t ∈ out, OutOK t) ∧ List.Forall₂ (fun rc t => rc.isK = recKExpected p t.2.1) rcs out

theorem postSQK_locals (C : Ctx) (p : BlockShape) (s : AState) (rcs : List RecShape)
    (out : List (IConstantVal × TargetMajor × List EIdx)) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSQK C p s rcs out a w s' st → PostSQK C p s rcs out a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h0, h1, h2, h3⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2, h3⟩

theorem pure_ok_sq {α : Type} {a b : α} {s s' : AState} (h : (pure a : AM α) s = .ok (b, s')) : a = b ∧ s = s' := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem sqk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sqkLocals → (ctxEnv C ++ sqkParams.zip vals).get x = none :=
  Knot.params_none C sqkLocals sqkParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **The records' K flags** from record `i` on. -/
theorem sqk_spec (C : Ctx) (hok : CtxOK C) (hc : SQKCodes C) (p : BlockShape) (osh : Nat)
    (hsh : ShapeRep C C.H osh p) (hne : 0 < p.members.length)
    (hni : ∀ ms, p.members[0]? = some ms → ms.nIdx < 2 ^ 64)
    (rcs : List RecShape) (orr : Nat) (hR : PtrsRep C C.H orr (RecRep C C.H) rcs)
    (out : List (IConstantVal × TargetMajor × List EIdx)) (oo : Nat) (hO : PRep C C.H oo (fun H o t => RRRep C H o t) out)
    (hlen : rcs.length = out.length) :
    ∀ f i (s : AState), rcs.length - i = f → i ≤ rcs.length →
      SpecR (σ := σ) (Pre C s (sqkParams.zip [cellA C orr, cellA C oo, BitVec.ofNat 64 i, BitVec.ofNat 64 rcs.length,
        cellA C osh])) sqkBody s (streamKCheck p (rcs.drop i) (out.drop i)) (PostSQK C p s (rcs.drop i) (out.drop i)) := by
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = rcs.length := by omega
    subst hin
    refine specR_prologue (postSQK_locals _ _ _ _ _) (sqk_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hrl : rcs.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos rcs.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hR.2 (rcs.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1
        have : C.H.length ≤ C.HN := hHN
        omega
    have hlw := nd_lt_iff rcs.length rcs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sqkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, hlen, List.drop_length]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, by simp, List.Forall₂.nil⟩)
  | succ f ih =>
    intro i s hf hi
    have hil : i < rcs.length := by omega
    have hio : i < out.length := by omega
    refine specR_prologue (postSQK_locals _ _ _ _ _) (sqk_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : C.H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hrl : rcs.length < 2 ^ 61 := by
      obtain ⟨o', h1, -⟩ := hR.2 (rcs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hlw := nd_lt_iff i rcs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sqkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨ori, hori, hrr⟩ := hR.2 i hil
    obtain ⟨os, hosl, hosb, hosr⟩ := hO
    have hio' : i < os.length := by omega
    have hot : C.H[oo + 1 + i]? = some (cellA C os[i]) := by
      have := hosb.2 i (by simp; omega); simpa [List.getElem_map] using this
    obtain ⟨orh, ocv, omj, -, -, -, -, hom2, htm⟩ := hosr i hio hio'
    obtain ⟨oa, -, -, -, -, -, -, ⟨oc, hoc, hcr⟩, hmw, hmb⟩ := htm
    refine UD.specR_heapLoadI' (C := C) sqkRr _ (orr + 1 + i) _ hori (by decide)
      (by simp +decide [sev, Env.get, sqkParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) sqkT _ (oo + 1 + i) _ hot (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv]; exact cellA_mulIdx C oo i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) sqkOm _ (os[i] + 2) _ hom2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C os[i] 2) ?_
    refine UD.specR_heapLoadI' (C := C) sqkMw _ (omj + 2) _ hmw (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C omj 2) ?_
    rw [List.drop_eq_getElem_cons hil, List.drop_eq_getElem_cons hio]
    refine UD.specR_heapLoadI' (C := C) sqkOq _ (omj + 1) _ hoc (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C omj) ?_
    refine UD.specR_heapLoadI' (C := C) sqkNc (vv sqkOq) oc _ hcr.1 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hcl2 := ctorsRep_len hcr
    have hlt := nd_lt_iff out[i].2.1.ctors.length (2 ^ 58) (by omega) (by omega)
    by_cases hc58 : out[i].2.1.ctors.length < 2 ^ 58
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    -- no rules where the block has none
    obtain ⟨-, -, -, -, -, hlgc, -, ⟨fw, bw, hfw, -, hfl⟩⟩ := id hsh
    have hfwE : fw = boolW p.flags.isSome := by
      cases hpf : p.flags with
      | none => rw [hpf] at hfl; exact hfl
      | some fl => rw [hpf] at hfl; exact hfl.1
    subst hfwE
    obtain ⟨-, -, -, -, ⟨wr, hwr, hrls⟩, hisk⟩ := hrr
    obtain ⟨orl, rfl, hrl0, hrlr⟩ := rulesE_len hrls
    refine UD.specR_heapLoadI' (C := C) sqkFg _ (osh + 7) _ hfw (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv]; exact cellA_add_ofNat C osh 7) ?_
    refine UD.specR_heapLoadI' (C := C) sqkLg _ (osh + 5) _ hlgc (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
    refine UD.specR_heapLoadI' (C := C) sqkRl _ (ori + 4) _ hwr (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 4) ?_
    refine UD.specR_heapLoadI' (C := C) sqkNr (vv sqkRl) orl _ hrl0 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hrll : rcs[i].rules.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos rcs[i].rules.length with h0 | hpos
      · omega
      · obtain ⟨q, h1, -⟩ := hrlr (rcs[i].rules.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hnre : (!rcs[i].rules.isEmpty) = decide (rcs[i].rules.length ≠ 0) := by
      cases rcs[i].rules <;> simp
    refine specR_ifI _ (boolW (p.noRules && !rcs[i].rules.isEmpty)) (by
        have h1 := sev_nrlE (Γ := (sqkNr, BitVec.ofNat 64 rcs[i].rules.length) :: (sqkRl, cellA C orl) ::
          (sqkLg, boolW p.large) :: (sqkFg, boolW p.flags.isSome) :: []) (fg := vv sqkFg) (lg := vv sqkLg) (p := p)
          (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons])
        rw [noRules_eq, hnre]
        have h0 : (BitVec.ofNat 64 rcs[i].rules.length = 0#64) ↔ rcs[i].rules.length = 0 := by
          constructor
          · intro e; have := congrArg BitVec.toNat e; simp at this; omega
          · intro e; rw [e]
        simp only [nrlE, sev, Env.get_cons, Env.get]
        by_cases hz : rcs[i].rules.length = 0 <;> cases p.flags.isSome <;> cases p.large <;>
          simp +decide [Env.get_cons, hz, h0, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h00 => ?_)
    have hnrf : (p.noRules && !rcs[i].rules.isEmpty) = false := by
      cases hh : (p.noRules && !rcs[i].rules.isEmpty)
      · rfl
      · rw [hh] at h00; exact absurd h00 (by decide)
    generalize hmem : out[i].2.1.member = mb at hmw hmb
    rcases mb with _ | tt
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have hbK : recKExpected p out[i].2.1 = false := by simp [recKExpected, hmem]
      refine specR_assignI sqkB (.const 0) (boolW false) (by decide) rfl ?_
      simp only [streamKCheck, hnrf, Bool.false_eq_true, if_false]
      rw [hbK]
      unfold sqkTail
      refine UD.specR_heapLoadI' (C := ctxH C C.H) sqkKi _ (ori + 5) _ hisk (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 5) ?_
      by_cases hK : false = rcs[i].isK
      swap
      · refine specR_ifI _ 0 (by
          simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
          exact fun h => hK (by cases hb : rcs[i].isK <;> simp_all [boolW])) (fun h => absurd rfl h) (fun _ => specR_hangI)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ← hK])
        (fun _ => ?_) (fun h => absurd h (by decide))
      rw [← hK]
      simp only [beq_self_eq_true, ite_true, pure_bind]
      refine specR_congr (m' := streamKCheck p (rcs.drop (i + 1)) (out.drop (i + 1)) >>= fun r => pure r)
        (by rw [bind_pure]) ?_
      refine specR_callNIH (C := ctxH C C.H) sqkX fSqk sqkParams
        [vv sqkOr, vv sqkR, .op .add [vv sqkI, .const 1], vv sqkN, vv sqkSh] sqkBody
        [cellA C orr, cellA C oo, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rcs.length, cellA C osh] (by decide) rfl
        (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], trivial⟩
        (PostSQK C p s (rcs.drop (i + 1)) (out.drop (i + 1)))
        (fun _ _ s' H' => s' = s ∧ H' = C.H ∧ (∀ t ∈ out.drop (i + 1), OutOK t) ∧
          List.Forall₂ (fun rc t => rc.isK = recKExpected p t.2.1) (rcs.drop (i + 1)) (out.drop (i + 1)))
        (fun a w s' st ⟨h1, h2, h3, h4⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h3, h4⟩, h2⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sqkParams _ rfl hlk)
          (ih (i + 1) s (by omega) (by omega)))
        (fun _ w s2 H2 _ ⟨e1, e2, hr, hr2⟩ => ?_)
      subst e1 e2
      exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, fun t' ht' => by
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact hc58
        · exact hr t' ht', List.Forall₂.cons (by rw [hbK]; exact hK.symm) hr2⟩)
    have htb := hmb tt rfl
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;>
        (intro h; have := congrArg BitVec.toNat h; simp at this; omega))
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [streamKCheck, hnrf, Bool.false_eq_true, if_false]
    refine specR_congr (m' := pure (recKExpected p out[i].2.1) >>= fun b => (if (rcs[i].isK == b) = true then pure () else
        ((fail (CheckError.invalid "recursor  declares k := ; the generated recursor of this block is K-like") : AM Unit) >>= fun _ => (pure () : AM Unit))) >>= fun _ => streamKCheck p (rcs.drop (i + 1)) (out.drop (i + 1)))
      (by simp only [pure_bind]; split <;> first | rfl | simp) ?_
    refine specR_callNIH (C := C) sqkB fKexp kxParams [vv sqkSh, vv sqkOq] kxBody [cellA C osh, cellA C oc] (by decide) rfl
      (by decide) hc.kx ⟨by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
      (fun b w s' st => (pure (recKExpected p out[i].2.1) : AM Bool) s = .ok (b, s') ∧ PostKX C s b w s' st)
      (fun b w s' H' => s = s' ∧ H' = C.H ∧ w = boolW b ∧ recKExpected p out[i].2.1 = b)
      (fun a w s' st ⟨hr, h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, ⟨h1.symm, rfl, h2, (pure_ok_sq hr).1⟩, h3⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu kxParams _ rfl hlk)
        (kx_spec C hok hc.fga p osh hsh hne hni out[i].2.1 tt hmem oc hcr (by omega) s)))
      (fun b w s1 H1 _ ⟨e1, e2, e3, hbK⟩ => ?_)
    subst e1 e2 e3
    unfold sqkTail
    refine UD.specR_heapLoadI' (C := ctxH C C.H) sqkKi _ (ori + 5) _ hisk (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 5) ?_
    by_cases hK : b = rcs[i].isK
    swap
    · refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact fun h => hK (by cases b <;> cases hb : rcs[i].isK <;> simp_all [boolW])) (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hK])
      (fun _ => ?_) (fun h => absurd h (by decide))
    subst hK
    simp only [beq_self_eq_true, ite_true, pure_bind]
    refine specR_congr (m' := streamKCheck p (rcs.drop (i + 1)) (out.drop (i + 1)) >>= fun r => pure r)
      (by rw [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C C.H) sqkX fSqk sqkParams
      [vv sqkOr, vv sqkR, .op .add [vv sqkI, .const 1], vv sqkN, vv sqkSh] sqkBody
      [cellA C orr, cellA C oo, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rcs.length, cellA C osh] (by decide) rfl
      (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sqkParams, ctxEnv], trivial⟩
      (PostSQK C p s (rcs.drop (i + 1)) (out.drop (i + 1)))
      (fun _ _ s' H' => s' = s ∧ H' = C.H ∧ (∀ t ∈ out.drop (i + 1), OutOK t) ∧
        List.Forall₂ (fun rc t => rc.isK = recKExpected p t.2.1) (rcs.drop (i + 1)) (out.drop (i + 1)))
      (fun a w s' st ⟨h1, h2, h3, h4⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h3, h4⟩, h2⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sqkParams _ rfl hlk)
        (ih (i + 1) s (by omega) (by omega)))
      (fun _ w s2 H2 _ ⟨e1, e2, hr, hr2⟩ => ?_)
    subst e1 e2
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, fun t' ht' => by
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact hc58
      · exact hr t' ht', List.Forall₂.cons hbK.symm hr2⟩)

end

/-! ## The records against the generated recursors -/

def sqrOr := ofString "sqr_or"
def sqrR := ofString "sqr_r"
def sqrI := ofString "sqr_i"
def sqrN := ofString "sqr_n"
def sqrRr := ofString "sqr_rr"
def sqrT := ofString "sqr_t"
def sqrOm := ofString "sqr_om"
def sqrOq := ofString "sqr_oq"
def sqrNc := ofString "sqr_nc"
def sqrRl := ofString "sqr_rl"
def sqrNr := ofString "sqr_nr"
def sqrX := ofString "sqr_x"
def sqrRcv := ofString "sqr_rcv"
def sqrTyR := ofString "sqr_tyr"
def sqrGcv := ofString "sqr_gcv"
def sqrTyG := ofString "sqr_tyg"
def sqrOrh := ofString "sqr_orh"
def sqrNh := ofString "sqr_nh"
def sqrRp := ofString "sqr_rp"
def sqrLg := ofString "sqr_lg"
def sqrLr := ofString "sqr_lr"
def sqrMi := ofString "sqr_mi"
def sqrRp0 := ofString "sqr_rp0"
def sqrMi0 := ofString "sqr_mi0"
def sqrCv0 := ofString "sqr_cv0"
def sqrTy0 := ofString "sqr_ty0"
def sqrNo := ofString "sqr_no"
def sqrNc0 := ofString "sqr_nc0"
def sqrNh0 := ofString "sqr_nh0"
def fSqr := ofString "streamRecsChecks"

def sqrZ := ofString "sqr_z"

/-- The last word is `1` at a block whose recursors carry no rules: every class is then taken without constructors. -/
def sqrParams : List MlS := [sqrOr, sqrR, sqrI, sqrN, sqrZ]
def sqrLocals : List MlS := [sqrRr, sqrT, sqrOm, sqrOq, sqrNc, sqrRl, sqrNr, sqrX, sqrRcv, sqrTyR, sqrGcv, sqrTyG,
  sqrOrh, sqrNh, sqrRp, sqrLg, sqrLr, sqrMi, sqrRp0, sqrMi0, sqrCv0, sqrTy0, sqrNo,
  sqrNc0, sqrNh0]

def sqrBody : ProgHOL 64 := prologue sqrLocals
  (.ite (.cmp .lower (vv sqrI) (vv sqrN))
    (.seq (.assign .local sqrRr (.load .one (.op .add [vv sqrOr, .op .add [.panop .mul [vv sqrI, .const 8], .const 8]])))
    (.seq (.assign .local sqrT (.load .one (.op .add [vv sqrR, .op .add [.panop .mul [vv sqrI, .const 8], .const 8]])))
    (.seq (.assign .local sqrOm (.load .one (.op .add [vv sqrT, .const 16])))
    (.seq (.assign .local sqrOq (.load .one (.op .add [vv sqrOm, .const 8])))
    (.seq (.assign .local sqrNc0 (.load .one (vv sqrOq)))
    (.seq (.assign .local sqrNc (.panop .mul [vv sqrNc0, .cmp .equal (vv sqrZ) (.const 0)]))
    (.seq (.assign .local sqrRl (.load .one (.op .add [vv sqrRr, .const 32])))
    (.seq (.assign .local sqrNr (.load .one (vv sqrRl)))
    (.ite (.cmp .equal (vv sqrNr) (vv sqrNc))
      (.seq (.call (some (some (.local, sqrX), none)) fSrs [vv sqrRl, vv sqrOq, .const 0, vv sqrNc])
      (.seq (.assign .local sqrRp0 (.load .one (.op .add [vv sqrRr, .const 8])))
      (.seq (.assign .local sqrMi0 (.load .one (.op .add [vv sqrRr, .const 16])))
      (.seq (.assign .local sqrCv0 (.load .one (vv sqrRr)))
      (.seq (.assign .local sqrTy0 (.load .one (.op .add [vv sqrCv0, .const 16])))
      (guardP sqrRp0 62 (guardP sqrMi0 62
      (.seq (.call (some (some (.local, sqrNo), none)) fSno [vv sqrOm, vv sqrRp0, vv sqrTy0, vv sqrMi0])
      (.ite (.cmp .equal (vv sqrNo) (.const 0)) hang
      (.seq (.assign .local sqrRcv (.load .one (vv sqrRr)))
      (.seq (.assign .local sqrTyR (.load .one (.op .add [vv sqrRcv, .const 16])))
      (.seq (.assign .local sqrGcv (.load .one (.op .add [vv sqrT, .const 8])))
      (.seq (.assign .local sqrTyG (.load .one (.op .add [vv sqrGcv, .const 16])))
      (.seq (.assign .local sqrLg (.load .one (.op .add [vv sqrGcv, .const 8])))
      (.seq (.assign .local sqrLr (.load .one (.op .add [vv sqrRcv, .const 8])))
      (.seq (.assign .local sqrMi (.load .one (.op .add [vv sqrRr, .const 16])))
      (.seq (.call (some (some (.local, sqrX), none)) fRtq [vv sqrTyR, vv sqrTyG, vv sqrLg, vv sqrLr, vv sqrMi])
        (.seq (.assign .local sqrOrh (.load .one (vv sqrT)))
        (.seq (.assign .local sqrNh0 (.load .one (vv sqrOrh)))
        (.seq (.assign .local sqrNh (.panop .mul [vv sqrNh0, .cmp .equal (vv sqrZ) (.const 0)]))
        (.ite (.cmp .equal (vv sqrNh) (vv sqrNc))
          (.seq (.assign .local sqrRp (.load .one (.op .add [vv sqrRr, .const 8])))
          (.ite (.cmp .lower (vv sqrRp) (.const (BitVec.ofNat 64 (2 ^ 62))))
            (.seq (.call (some (some (.local, sqrX), none)) fSr2 [vv sqrRl, vv sqrOrh, .const 0, vv sqrNc, vv sqrRp, vv sqrLg, vv sqrLr])
            (.seq (.call (some (some (.local, sqrX), none)) fSqr [vv sqrOr, vv sqrR, .op .add [vv sqrI, .const 1], vv sqrN, vv sqrZ])
              (.return (.const 0))))
            hang))
          hang)))))))))))))))))))))
      hang)))))))))
    (.return (.const 0)))

structure SQRCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  rtq : RTQCodes mode C
  srs : C.code.lookup fSrs = some (srsParams.map (fun p => (p, ShapeHOL.one)), srsBody, .one)
  sl : C.code.lookup fStripLams = some ([(pFu, .one), (pH, .one)], stripBody C fStripLams 5, .one)
  sr2 : C.code.lookup fSr2 = some (sr2Params.map (fun p => (p, ShapeHOL.one)), sr2Body, .one)
  rag : RAGCodes mode C
  sno : SNOCodes C
  self : C.code.lookup fSqr = some (sqrParams.map (fun p => (p, ShapeHOL.one)), sqrBody, .one)

section
variable {σ : Type}

/-- A generated recursor as the stream's records are checked against it: without constructors and right-hand sides
where the block's recursors carry no rules (`ruleOutAll`). -/
def outR (z : Bool) (g : IConstantVal × TargetMajor × List EIdx) : IConstantVal × TargetMajor × List EIdx :=
  if z then (g.1, { g.2.1 with ctors := [] }, []) else g

theorem outR_map (z : Bool) (out : List (IConstantVal × TargetMajor × List EIdx)) :
    out.map (outR z) = if z then ruleOutAll out else out := by
  cases z
  · have h : outR false = id := by funext g; rfl
    rw [h]; simp
  · simp [outR, ruleOutAll]

theorem outR_cv (z : Bool) (g : IConstantVal × TargetMajor × List EIdx) : (outR z g).1 = g.1 := by cases z <;> rfl

theorem outR_ctors (z : Bool) (g : IConstantVal × TargetMajor × List EIdx) :
    (outR z g).2.1.ctors = if z then [] else g.2.1.ctors := by cases z <;> rfl

theorem outR_rhss (z : Bool) (g : IConstantVal × TargetMajor × List EIdx) :
    (outR z g).2.2 = if z then [] else g.2.2 := by cases z <;> rfl

theorem outR_fire (z : Bool) (g : IConstantVal × TargetMajor × List EIdx) (rP : Nat) :
    generatedFire (outR z g).2.1 rP = generatedFire g.2.1 rP := by cases z <;> rfl

theorem outR_word (z : Bool) (n : Nat) : BitVec.ofNat 64 n * boolW (!z) = BitVec.ofNat 64 (if z then 0 else n) := by
  cases z <;> simp [boolW]

theorem streamRecCompare_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (rc : RecShape)
    (g : IConstantVal × TargetMajor × List EIdx) :
    streamRecCompare mode fe rc g = (unless rc.cvR.type == g.1.type do
      recTyCheck mode fe g.1.levelParams (rc.mI + 1) rc.cvR.type g.1.type) >>= fun _ =>
      streamRulesCheck mode fe g.1.levelParams rc.rP rc.rules g.2.2 := by
  unfold streamRecCompare; split <;> simp

theorem sqr_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sqrLocals → (ctxEnv C ++ sqrParams.zip vals).get x = none :=
  Knot.params_none C sqrLocals sqrParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **The records against the generated recursors** from record `i` on, at any environment. -/
theorem sqr_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hc : SQRCodes mode C)
    (rcs : List RecShape) (orr : Nat) (hR : PtrsRep C C.H orr (RecRep C C.H) rcs)
    (out : List (IConstantVal × TargetMajor × List EIdx)) (oo : Nat) (hO : PRep C C.H oo (fun H o t => RRRep C H o t) out)
    (hlen : rcs.length = out.length) (z : Bool) (hout : ∀ t ∈ out, OutOK t) (hrl : ∀ rc ∈ rcs, rc.rules.length < 2 ^ 58)
    (hlr : ∀ rc ∈ rcs, rc.cvR.levelParams.length < 2 ^ 59)
    (hks : ∀ rc ∈ rcs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
      ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega))) :
    ∀ f i (H : List (BitVec 64)) (s : AState), rcs.length - i = f → i ≤ rcs.length → C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (sqrParams.zip [cellA C orr, cellA C oo, BitVec.ofNat 64 i,
        BitVec.ofNat 64 rcs.length, boolW z])) sqrBody s
        (streamRecsCheck mode C.fe (rcs.drop i) ((out.map (outR z)).drop i))
        (Decl.PostU (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp
    have hin : i = rcs.length := by omega
    subst hin
    refine specR_prologue (Decl.postU_locals _) (sqr_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hrl' : rcs.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos rcs.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hR.2 (rcs.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1
        have := hp.length_le
        have : H.length ≤ C.HN := hHN
        omega
    have hlw := nd_lt_iff rcs.length rcs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sqrParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.drop_of_length_le (by simp; omega)]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp
    have hil : i < rcs.length := by omega
    have hio : i < out.length := by omega
    refine specR_prologue (Decl.postU_locals _) (sqr_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hrcl : rcs.length < 2 ^ 61 := by
      obtain ⟨o', h1, -⟩ := hR.2 (rcs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := hp.length_le
      omega
    have hlw := nd_lt_iff i rcs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sqrParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨ori, hori, hrr⟩ := hR.2 i hil
    obtain ⟨os, hosl, hosb, hosr⟩ := hO
    have hio' : i < os.length := by omega
    have hot : C.H[oo + 1 + i]? = some (cellA C os[i]) := by
      have := hosb.2 i (by simp; omega); simpa [List.getElem_map] using this
    obtain ⟨orh, ocv, omj, horh, hrh, hocv, hcv, hom2, htm⟩ := hosr i hio hio'
    obtain ⟨oa, -, -, -, -, -, -, ⟨oc, hoc, hcr⟩, -, -⟩ := id htm
    obtain ⟨⟨ocr, hocr, hcvr⟩, hrp, hmi, -, ⟨wr, hwr, hrls⟩, -⟩ := hrr
    obtain ⟨orl, rfl, hrl0, hrlr⟩ := rulesE_len hrls
    have hc58 : out[i].2.1.ctors.length < 2 ^ 58 := hout out[i] (List.getElem_mem hio)
    have hrli := hrl rcs[i] (List.getElem_mem hil)
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrRr _ (orr + 1 + i) _ (get_prefix hori hp) (by decide)
      (by simp +decide [sev, Env.get, sqrParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrT _ (oo + 1 + i) _ (get_prefix hot hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv]; exact cellA_mulIdx C oo i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrOm _ (os[i] + 2) _ (get_prefix hom2 hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C os[i] 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrOq _ (omj + 1) _ (get_prefix hoc hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C omj) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrNc0 (vv sqrOq) oc _ (get_prefix hcr.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    set g := outR z out[i] with hgd
    have hg1 : g.1 = out[i].1 := outR_cv z _
    have hgc : g.2.1.ctors = if z then [] else out[i].2.1.ctors := outR_ctors z _
    have hgr : g.2.2 = if z then [] else out[i].2.2 := outR_rhss z _
    have hgcl : g.2.1.ctors.length = if z then 0 else out[i].2.1.ctors.length := by rw [hgc]; cases z <;> rfl
    have hgrl : g.2.2.length = if z then 0 else out[i].2.2.length := by rw [hgr]; cases z <;> rfl
    refine specR_assignI sqrNc _ (BitVec.ofNat 64 g.2.1.ctors.length) (by decide) (by
      rw [hgcl, ← outR_word]
      exact sev_mulE (by simp +decide [sev, Env.get_cons]) (sev_notB (by
        simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv]))) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrRl _ (ori + 4) _ (get_prefix hwr hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 4) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrNr (vv sqrRl) orl _ (get_prefix hrl0 hp) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    rw [List.drop_eq_getElem_cons hil, List.drop_eq_getElem_cons (show i < (out.map (outR z)).length by simpa using hio),
      List.getElem_map]
    change SpecR _ _ _ (streamRecsCheck mode C.fe (rcs[i] :: rcs.drop (i + 1)) (g :: (out.map (outR z)).drop (i + 1))) _
    have hgc58 : g.2.1.ctors.length < 2 ^ 58 := by rw [hgcl]; split <;> omega
    by_cases hlen1 : rcs[i].rules.length = g.2.1.ctors.length
    swap
    · refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; apply hlen1
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this) (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlen1])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [streamRecsCheck, streamRecCheck, bind_assoc]
    have hcrH : ∀ j (hj : j < g.2.1.ctors.length), ∃ oc', H[oc + 1 + 2 * j]? = some (cellA C oc') ∧
        CVRep C H oc' g.2.1.ctors[j].1 ∧ NatE H (oc + 2 + 2 * j) g.2.1.ctors[j].2 := by
      have h0 := (ctorsRep_mono hp hcr).2
      revert hgc; generalize g.2.1.ctors = cs'
      intro e; subst e
      cases z
      · exact h0
      · intro j hj; exact absurd hj (by simp)
    refine specR_callNIH (C := ctxH C H) sqrX fSrs srsParams [vv sqrRl, vv sqrOq, .const 0, vv sqrNc] srsBody
      [cellA C orl, cellA C oc, BitVec.ofNat 64 0, BitVec.ofNat 64 g.2.1.ctors.length] (by decide) rfl (by decide)
      hc.srs
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], by simp [sev], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostSame (ctxH C H) s) (fun _ _ s' H' => s = s' ∧ H = H')
      (fun a w s' st ⟨h1, h2⟩ => ⟨H, List.prefix_refl _, ⟨h1.symm, rfl⟩, h2⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu srsParams _ rfl hlk)
        (srs_spec (ctxH C H) hc.srs rcs[i].rules orl (get_prefix hrl0 hp)
          (fun j hj => let ⟨q, h1, h2⟩ := hrlr j hj; ⟨q, get_prefix h1 hp, ruleE_mono' hp h2⟩)
          g.2.1.ctors oc hcrH hlen1 hgc58 _ 0 s rfl (by omega)))
      (fun _ w s3 H3 _ ⟨e1, e2⟩ => ?_)
    subst e1 e2
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrRp0 _ (ori + 1) _ (get_prefix hrp.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ori) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrMi0 _ (ori + 2) _ (get_prefix hmi.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrCv0 _ ori _ (get_prefix hocr hp) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sqrTy0 _ (ocr + 2) _ (get_prefix hcvr.2.2 hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ocr 2) ?_
    have hrpb0 := hrp.2
    have hmib0 := hmi.2
    refine specR_guardI sqrRp0 rcs[i].rP 62 (by decide) (by simp +decide [Env.get_cons]) (by omega) (fun hrp62' => ?_)
    refine specR_guardI sqrMi0 rcs[i].mI 62 (by decide) (by simp +decide [Env.get_cons]) (by omega) (fun hmi62 => ?_)
    rw [hgd, outR_fire, ← hgd, ← bind_assoc]
    refine specR_callNIH (C := ctxH C H) sqrNo fSno snoParams [vv sqrOm, vv sqrRp0, vv sqrTy0, vv sqrMi0] snoBody
      [cellA C omj, BitVec.ofNat 64 rcs[i].rP, Enc.idxW rcs[i].cvR.type, BitVec.ofNat 64 rcs[i].mI] (by decide) rfl
      (by decide) hc.sno.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu snoParams _ rfl hlk)
        (sno_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_trg hc.sno) out[i].2.1 omj (tmRep_mono hp htm) rcs[i].rP
          rcs[i].mI hrp62' hmi62 rcs[i].cvR.type s))
      (fun b w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    have hpH1 : C.H <+: H1 := hp.trans hp1'
    cases b
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ↓reduceIte, pure_bind]
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrRcv _ ori _ (get_prefix hocr hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrTyR _ (ocr + 2) _ (get_prefix hcvr.2.2 hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ocr 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrGcv _ (os[i] + 1) _ (get_prefix hocv hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[i]) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrTyG _ (ocv + 2) _ (get_prefix hcv.2.2 hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ocv 2) ?_
    obtain ⟨wg, hwg, hlg⟩ := hcv.2.1
    obtain ⟨wlr, hwlr, hllr⟩ := hcvr.2.1
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrLg _ (ocv + 1) _ (get_prefix hwg hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocv) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrLr _ (ocr + 1) _ (get_prefix hwlr hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocr) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) sqrMi _ (ori + 2) _ (get_prefix hmi.1 hpH1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 2) ?_
    rw [streamRecCompare_eq, bind_assoc, hg1]
    obtain ⟨ks, hkl, hksi⟩ := hks rcs[i] (List.getElem_mem hil)
    refine specR_callNIH (C := ctxH C H1) sqrX fRtq rtqParams [vv sqrTyR, vv sqrTyG, vv sqrLg, vv sqrLr, vv sqrMi]
      rtqBody [Enc.idxW rcs[i].cvR.type, Enc.idxW out[i].1.type, wg, wlr, BitVec.ofNat 64 rcs[i].mI]
      (by decide) rfl (by decide) hc.rtq.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rtqParams _ rfl hlk)
        (rtq_spec mode ra (ctxH C H1) (ctxOK_H hok H1) hs (by ctx_trg hc.rtq) out[i].1.levelParams
          rcs[i].cvR.levelParams wg wlr (enlist_mono hpH1 hlg) (enlist_mono hpH1 hllr)
          (hlr rcs[i] (List.getElem_mem hil)) ks hkl hksi rcs[i].mI hmi.2 rcs[i].cvR.type out[i].1.type s1))
      (fun _ w s3' H0 hp0 _ => ?_)
    have hp0' : H1 <+: H0 := hp0
    have hpC0 : C.H <+: H0 := hpH1.trans hp0'
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN0 => ?_)
    have hHN0' : H0.length ≤ C.HN := hHN0
    refine UD.specR_heapLoadI' (C := ctxH C H0) sqrOrh _ os[i] _ (get_prefix horh hpC0) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hnh : H0[orh]? = some (BitVec.ofNat 64 out[i].2.2.length) := by simpa using get_prefix hrh.1 hpC0
    refine UD.specR_heapLoadI' (C := ctxH C H0) sqrNh0 (vv sqrOrh) orh _ hnh (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_assignI sqrNh _ (BitVec.ofNat 64 g.2.2.length) (by decide) (by
      rw [hgrl, ← outR_word]
      exact sev_mulE (by simp +decide [sev, Env.get_cons]) (sev_notB (by
        simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv]))) ?_
    have hrhb : out[i].2.2.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos out[i].2.2.length with h0 | hpos
      · omega
      · have h1 := hrh.2 (out[i].2.2.length - 1) (by simp; omega)
        have := (List.getElem?_eq_some_iff.mp h1).1
        have := hpC0.length_le
        omega
    have hgrb : g.2.2.length < 2 ^ 61 := by rw [hgrl]; split <;> omega
    by_cases hlen2 : g.2.2.length = g.2.1.ctors.length
    swap
    · refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; apply hlen2
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this) (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlen2])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine UD.specR_heapLoadI' (C := ctxH C H0) sqrRp _ (ori + 1) _ (get_prefix hrp.1 hpC0) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ori) ?_
    have hrpb := hrp.2
    have hlt := nd_lt_iff rcs[i].rP (2 ^ 62) (by omega) (by omega)
    by_cases hrp62 : rcs[i].rP < 2 ^ 62
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_callNIH (C := ctxH C H0) sqrX fSr2 sr2Params
      [vv sqrRl, vv sqrOrh, .const 0, vv sqrNc, vv sqrRp, vv sqrLg, vv sqrLr] sr2Body
      [cellA C orl, cellA C orh, BitVec.ofNat 64 0, BitVec.ofNat 64 g.2.2.length, BitVec.ofNat 64 rcs[i].rP, wg, wlr]
      (by decide) rfl (by decide) hc.sr2
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], by simp [sev],
        by simp +decide [sev, Env.get_cons, hlen2], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], trivial⟩
      (Decl.PostU (ctxH C H0)) (fun _ _ _ _ => True)
      (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sr2Params _ rfl hlk)
        (sr2_spec ra (ctxH C H0) (ctxOK_H hok H0) hs hc.sl hc.sr2 mode (by ctx_trg hc.rag) out[i].1.levelParams
          rcs[i].cvR.levelParams wg wlr (enlist_mono hpC0 hlg) (enlist_mono hpC0 hllr) (hlr rcs[i] (List.getElem_mem hil))
          ks hkl hksi rcs[i].rP hrp62 rcs[i].rules orl
          (fun j hj => let ⟨q, h1, h2⟩ := hrlr j hj; ⟨q, get_prefix h1 hpC0, ruleE_mono' hpC0 h2⟩)
          g.2.2 orh (by
            have h0 := (blkAt_mono hrh hpC0).2
            revert hgr; generalize g.2.2 = rs'
            intro e; subst e
            cases z
            · intro j hj
              have h1 := h0 j (by rw [List.length_map]; exact hj)
              rw [List.getElem_map] at h1; exact h1
            · intro j hj; exact absurd hj (by simp)) (by omega) (by omega) _ 0 H0 s3' rfl (by omega) (List.prefix_refl _)))
      (fun _ w s4 H4 hp4 _ => ?_)
    have hp4' : H0 <+: H4 := hp4
    refine specR_congr (m' := streamRecsCheck mode C.fe (rcs.drop (i + 1)) ((out.map (outR z)).drop (i + 1)) >>= fun r => pure r)
      (by rw [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H4) sqrX fSqr sqrParams
      [vv sqrOr, vv sqrR, .op .add [vv sqrI, .const 1], vv sqrN, vv sqrZ] sqrBody
      [cellA C orr, cellA C oo, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rcs.length, boolW z] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sqrParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H4)) (fun _ _ _ _ => True)
      (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sqrParams _ rfl hlk)
        (ih (i + 1) H4 s4 (by omega) (by omega) (hpC0.trans hp4')))
      (fun _ w s5 H5 hp5 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H5, hp1'.trans (hp0'.trans (hp4'.trans hp5)), sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
