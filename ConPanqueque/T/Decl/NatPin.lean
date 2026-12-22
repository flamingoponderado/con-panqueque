import ConPanqueque.T.Decl.Names
import ConPanqueque.T.Decl.FeSwitch
import ConPanqueque.T.Decl.CertEqs
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The structural `Nat` operations' gate

`checkStructuralNatPin`: a definition at one of the seven structural `Nat` operations' names (`Nat.pred`,
`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq`, `Nat.ble`) is held to its pinned shape and its
recurrence equations. The twin's reads at the environment with the definition pushed (`fe.push ci`) are the
port's reads at the environment without it, the definition's own name answered by the definition: a pinned
lookup that hits it answers as a definition would, or the port stops. The equations are interned exactly as
the twin interns them, the operation substituted by its value, and each one certified by the knot's `defeq` at
depth `2`.

This file: `natLitSupported` at the pushed environment (`nlBody`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def npN := ofString "np_n"
def npA := ofString "np_a"
def npW := ofString "np_w"
def npQ := ofString "np_q"
def npG := ofString "np_g"
def npP := ofString "np_p"
def npL := ofString "np_l"
def npT := ofString "np_t"
def npR := ofString "np_r"
def npD := ofString "np_d"
def npE := ofString "np_e"
def npF := ofString "np_f"
def fNl := ofString "natLitSupportedAt"

def ldPin (C : Ctx) (x : MlS) (i : Nat) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + i))))) k

def nlLocals : List MlS := [npA, npW, npQ, npG, npP, npL, npT, npR]

/-- One of `natLitSupported`'s three lookups: the pin `i`, its record (the definition's own name answers
`false`: a definition has none of the three shapes), its tag `tg`, then the shape test `f` on the record's
level-parameter count and type. -/
def nlStep (C : Ctx) (i tg : Nat) (f : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local npA (.load .one (.const (ecell C (C.PO + i)))))
  (.ite (.cmp .equal (vv npA) (vv npN)) (.return (.const 0))
  (envFindP C npW (vv npA)
  (.ite (.cmp .equal (vv npW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local npQ (.op .sub [vv npW, .const 1]))
  (.seq (.assign .local npG (.load .one (vv npQ)))
  (.ite (.cmp .notEqual (vv npG) (.const (BitVec.ofNat 64 tg))) (.return (.const 0))
  (.seq (.assign .local npP (.load .one (.op .add [vv npQ, .const 16])))
  (.seq (.assign .local npL (.load .one (vv npP)))
  (.seq (.assign .local npT (.load .one (.op .add [vv npQ, .const 24])))
  (.seq (.call (some (some (.local, npR), none)) f [vv npL, vv npT])
  (.ite (.cmp .equal (vv npR) (.const 0)) (.return (.const 0)) k)))))))))))

def nlBody (C : Ctx) : ProgHOL 64 := prologue nlLocals
  (nlStep C PIN_NAT 3 fLss (nlStep C PIN_NAT_ZERO 4 fLsz (nlStep C PIN_NAT_SUCC 4 fLsu (.return (.const 1)))))

def npX := ofString "np_x"
def fNcod := ofString "natOpCodAt"
def fNty := ofString "natOpTyAt"
def ncodLocals : List MlS := [npA, npW, npQ, npP, npL, npT, npD, npE, npG, npR]

/-- `natOpCod`: the codomain `e` of the operation `n`'s type (`Bool`, stored level-free in `Sort 1`, for the
comparisons; `Nat` otherwise). A pushed environment's `Bool` that is the definition itself stops. -/
def ncodBody (C : Ctx) : ProgHOL 64 := prologue ncodLocals
  (ldPin C npD PIN_NAT_BEQ (ldPin C npE PIN_NAT_BLE
  (.ite (.op .or [.cmp .equal (vv npN) (vv npD), .cmp .equal (vv npN) (vv npE)])
    (ldPin C npA PIN_BOOL
    (.seq (.assign .local npG (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
    (.seq (.call (some (some (.local, npR), none)) fInternConst [vv npA, vv npG])
    (.ite (.cmp .notEqual (vv npX) (vv npR)) (.return (.const 0))
    (.ite (.cmp .equal (vv npA) (vv npN)) hang
    (envFindP C npW (vv npA)
    (.ite (.cmp .equal (vv npW) (.const 0)) (.return (.const 0))
    (.seq (.assign .local npQ (.op .sub [vv npW, .const 1]))
    (.seq (.assign .local npP (.load .one (.op .add [vv npQ, .const 16])))
    (.seq (.assign .local npL (.load .one (vv npP)))
    (.seq (.assign .local npT (.load .one (.op .add [vv npQ, .const 24])))
    (.seq (.call (some (some (.local, npR), none)) fLss [vv npL, vv npT])
      (.return (vv npR))))))))))))))
    (ldPin C npA PIN_NAT
    (.seq (.assign .local npG (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
    (.seq (.call (some (some (.local, npR), none)) fInternConst [vv npA, vv npG])
      (.return (.cmp .equal (vv npX) (vv npR)))))))))


/-- The code `natLitSupportedAt` calls. -/
structure NlCodes (C : Ctx) : Prop where
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  ss : C.code.lookup fLss = some (lsParams.map (fun p => (p, ShapeHOL.one)), lssBody C, .one)
  sz : C.code.lookup fLsz = some (lsParams.map (fun p => (p, ShapeHOL.one)), lszBody C, .one)
  su : C.code.lookup fLsu = some (lsParams.map (fun p => (p, ShapeHOL.one)), lsuBody C, .one)
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  ar : C.code.lookup fArr = some (arParams.map (fun p => (p, ShapeHOL.one)), arrBody, .one)
  pim : C.code.lookup fPim = some (pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one)
  ncod : C.code.lookup fNcod = some ([npN, npX].map (fun p => (p, ShapeHOL.one)), ncodBody C, .one)

section
variable {σ : Type}

theorem nl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nlLocals → (ctxEnv C ++ [npN].zip vals).get x = none :=
  Knot.params_none C nlLocals [npN] vals (by decide) (by decide)

theorem bif_false_bind (K : AM Bool) :
    ((pure false : AM Bool) >>= fun b => if (!b) = true then pure false else K) = pure false := rfl

/-- One step of `natLitSupported` (`nlStep`), from any heap over `C0`'s. -/
theorem nl_step (C0 : Ctx) (hok0 : CtxOK C0) (hc : NlCodes C0) (i : Nat) (hi : i < pinCount) (tg : Nat)
    (htg : tg < 2 ^ 63) (f : MlS) (B : Ctx → ProgHOL 64)
    (hf : ∀ H' : List (BitVec 64), (ctxH C0 H').code.lookup f = some (lsParams.map (fun p => (p, ShapeHOL.one)),
      B (ctxH C0 H'), .one))
    (sh : Option IConstantInfo → AM Bool) (hnone : sh none = pure false)
    (htag : ∀ ci, UD.ciTag ci ≠ tg → sh (some ci) = pure false)
    (hB : ∀ ci, UD.ciTag ci = tg → ∀ (C : Ctx) (s : AState), CtxOK C → C.code = C0.code →
      ci.toConstantVal.levelParams.length < 2 ^ 62 →
      SpecR (σ := σ) (Pre C s (lsParams.zip [BitVec.ofNat 64 ci.toConstantVal.levelParams.length,
        Enc.idxW ci.toConstantVal.type])) (B C) s (sh (some ci)) (PostB C))
    (ci0 : IConstantInfo) (htg0 : UD.ciTag ci0 ≠ tg)
    (H : List (BitVec 64)) (hH : C0.H <+: H) (s : AState) (Γ : Env) (hΓ : Γ = ctxEnv C0 ++ [(npN, Enc.idxW ci0.name)])
    (Γ0 : Env) (hΓ0 : ∀ x, x ∉ nlLocals → Γ0.get x = Γ.get x)
    (k : ProgHOL 64) (K : AM Bool)
    (hk : ∀ H' s' Γ', H <+: H' → (∀ x, x ∉ nlLocals → Γ'.get x = Γ.get x) →
      SpecR (σ := σ) (Inv (ctxH C0 H') s' Γ' [] (ctxLocals ++ nlLocals)) k s' K (PostB C0)) :
    SpecR (σ := σ) (Inv (ctxH C0 H) s Γ0 [] (ctxLocals ++ nlLocals)) (nlStep C0 i tg f k) s
      (pinAt i >>= fun a => sh ((C0.fe.push ci0).find? a) >>= fun b => if (!b) = true then pure false else K)
      (PostB C0) := by
  have hok := ctxOK_H hok0 H
  have gN : Γ0.get npN = some (Enc.idxW ci0.name) := by
    rw [hΓ0 npN (by decide), hΓ]; simp +decide [Env.get, ctxEnv]
  have gKb : Γ0.get lKb = some C0.KB := by
    rw [hΓ0 lKb (by decide), hΓ]; simp +decide [Env.get, ctxEnv]
  have hret : ∀ (Γ' : Env) (s' : AState),
      SpecR (σ := σ) (Inv (ctxH C0 H) s' Γ' [] (ctxLocals ++ nlLocals)) (.return (.const 0)) s' (pure false) (PostB C0) :=
    fun Γ' s' => specR_returnI _ 0 rfl (fun t ht => ⟨H, hH, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  unfold nlStep
  refine specR_pinAtI hok i hi npA (by decide) ?_
  generalize (ctxH C0 H).pins.names[i]'(by rw [hok.pinsRel.1]; exact hi) = a
  refine specR_ifI _ (boolW (a == ci0.name)) (by simp +decide [sev, Env.get, gN]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h => ?_)
  · have e : (ci0.name == a) = true := by
      cases e : (a == ci0.name) <;> simp_all [boolW] <;> exact (eq_of_beq e).symm
    rw [IFEnv.find?_push, ite_eq_left e, htag ci0 htg0]
    exact hret _ s
  · have e : (ci0.name == a) = false := by
      cases e : (a == ci0.name) <;> simp_all [boolW]
      intro h'; exact e h'.symm
    rw [IFEnv.find?_push, ite_eq_right (by simp [e])]
    refine specR_envFindI hok hc.mg hc.mp npW (vv npA) a (by decide) (by simp) (by simp +decide [Env.get, gKb]; rfl) ?_
    have hrel := find_rel hok (a)
    revert hrel
    rcases hfind : (ctxH C0 H).fe.find? a with _ | ci
    · intro hrel; simp only at hrel
      rw [hrel]
      have hf0 : C0.fe.find? a = none := hfind
      rw [hf0, hnone]
      refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact hret _ s
    intro ⟨o, hm, hci⟩
    rw [hm]
    have hf0 : C0.fe.find? a = some ci := hfind
    rw [hf0]
    refine specR_atEntry fun t ht => ?_
    have hoE : o < (ctxH C0 H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI npQ _ (ecell (ctxH C0 H) o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub _ o) ?_
    refine specR_envLoadI npG (vv npQ) o _ (by decide) (by simp) (UD.cie_tag hci) ?_
    by_cases ht' : UD.ciTag ci = tg
    · have hci6 : UD.ciTag ci < 6 := by cases ci <;> simp [UD.ciTag]
      refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ht']) (fun h => absurd rfl h)
        (fun _ => ?_)
      obtain ⟨ol, hlw, hblk⟩ : ∃ ol, (ctxH C0 H).EH[o + 2]? = some ((ctxH C0 H).EB + BitVec.ofNat 64 (8 * ol)) ∧
          EBlk (ctxH C0 H).EH ol (ci.toConstantVal.levelParams.map Enc.idxW) := by
        obtain ⟨-, ⟨w, hw, ol, rfl, he⟩, -⟩ := hci.1
        exact ⟨ol, by rw [show o + 2 = o + 1 + 1 by omega]; exact hw, he⟩
      refine specR_envLoadI npP (.op .add [vv npQ, .const 16]) (o + 2) _ (by decide)
        (by simp +decide [sev, vv]; exact UD.ecell_add16 _ o) hlw ?_
      have hl0 : (ctxH C0 H).EH[ol]? = some (BitVec.ofNat 64 ci.toConstantVal.levelParams.length) := by
        have := hblk.1; simpa using this
      refine specR_envLoadI npL (vv npP) ol _ (by decide) (by simp; rfl) hl0 ?_
      obtain ⟨-, -, hty⟩ := hci.1
      refine specR_envLoadI npT (.op .add [vv npQ, .const 24]) (o + 3) _ (by decide)
        (by simp +decide [sev, vv]; exact ecell_add24 _ o) (by simpa using hty) ?_
      have hlp : ci.toConstantVal.levelParams.length < 2 ^ 61 := by
        have := eblk_small hok ht.sr (show EBlk (ctxH C0 H).EH ol (ci.toConstantVal.levelParams.map Enc.idxW) from hblk)
        simpa using this
      refine specR_callNIH (C := ctxH C0 H) npR f lsParams [vv npL, vv npT] (B (ctxH C0 H))
        [BitVec.ofNat 64 ci.toConstantVal.levelParams.length, Enc.idxW ci.toConstantVal.type] (by decide) rfl
        (by decide) (hf H) ⟨by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩
        (PostB (ctxH C0 H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lsParams _ rfl hlk)
          (hB ci ht' (ctxH C0 H) s hok rfl (by omega)))
        (fun b w s' H' hp hw => ?_)
      subst hw
      refine specR_ifI _ (boolW (!b)) (by simp +decide [sev, Env.get]; cases b <;> rfl) (fun h => ?_) (fun h => ?_)
      · have hb : b = false := by cases b <;> simp_all [boolW]
        subst hb
        exact specR_returnI _ 0 rfl (fun t ht => ⟨H', hH.trans hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hb : b = true := by cases b <;> simp_all [boolW]
        subst hb
        exact hk H' s' _ hp (fun x hx => by
          simp only [nlLocals, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
          simp [Env.get_cons, h1, h2, h3, h4, h5, h6, h7, h8, hΓ0 x (by simp [nlLocals]; tauto)])
    · have hne : BitVec.ofNat 64 (UD.ciTag ci) ≠ BitVec.ofNat 64 tg := by
        intro e
        have hci6 : UD.ciTag ci < 6 := by cases ci <;> simp [UD.ciTag]
        exact ht' ((UD.ofNat_eq_iff_small _ _ (by omega) (by omega)).mp e)
      refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      rw [htag ci ht']
      exact hret _ s

theorem bif_bind_true (m : AM Bool) : (m >>= fun b => if (!b) = true then pure false else pure true) = m := by
  have e : (fun b : Bool => (if (!b) = true then pure false else pure true : AM Bool)) = pure := by
    funext b; cases b <;> rfl
  rw [e, bind_pure]

/-- **`natLitSupported`** at the environment with a definition `ci` pushed (its name in `npN`). -/
theorem nl_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NlCodes C) (s : AState)
    (ci : IConstantInfo) (hd : UD.ciTag ci = 1) :
    SpecR (σ := σ) (Pre C s [(npN, Enc.idxW ci.name)]) (nlBody C) s (natLitSupported (C.fe.push ci)) (PostB C) := by
  refine specR_prologue (postB_locals C) (nl_none C [Enc.idxW ci.name]) ?_
  unfold natLitSupported
  simp only [pinNat, pinNatZero, pinNatSucc]
  refine nl_step C hok hc PIN_NAT (by decide) 3 (by decide) fLss lssBody (fun _ => hc.ss)
    natIndOk rfl (fun ci h => by cases ci <;> first | rfl | (exact absurd rfl h))
    (fun ci h C' s' hok' _ hl => by
      cases ci <;> simp [UD.ciTag] at h
      exact lss_spec C' hok' s' _ hl _)
    ci (by rw [hd]; decide) C.H (List.prefix_refl _) s _ rfl _ (fun _ _ => rfl) _ _ (fun H1 s1 Γ1 hp1 hΓ1 => ?_)
  refine nl_step C hok hc PIN_NAT_ZERO (by decide) 4 (by decide) fLsz lszBody (fun _ => hc.sz)
    natZeroOk rfl (fun ci h => by cases ci <;> first | rfl | (exact absurd rfl h))
    (fun ci h C' s' hok' he hl => by
      cases ci <;> simp [UD.ciTag] at h
      exact lsz_spec ra C' hok' (by rw [he]; exact hc.ic) s' _ hl _)
    ci (by rw [hd]; decide) H1 hp1 s1 _ rfl _ hΓ1 _ _ (fun H2 s2 Γ2 hp2 hΓ2 => ?_)
  refine specR_congr (m' := pinAt PIN_NAT_SUCC >>= fun a => natSuccOk ((C.fe.push ci).find? a) >>= fun b =>
    if (!b) = true then pure false else pure true) (by simp only [bif_bind_true]) ?_
  refine nl_step C hok hc PIN_NAT_SUCC (by decide) 4 (by decide) fLsu lsuBody (fun _ => hc.su)
    natSuccOk rfl (fun ci h => by cases ci <;> first | rfl | (exact absurd rfl h))
    (fun ci h C' s' hok' he hl => by
      cases ci <;> simp [UD.ciTag] at h
      exact lsu_spec ra C' hok' (by rw [he]; exact hc.ic) (by rw [he]; exact hc.ar) s' _ hl _)
    ci (by rw [hd]; decide) H2 (hp1.trans hp2) s2 _ rfl _ hΓ2 _ _ (fun H3 s3 Γ3 hp3 hΓ3 => ?_)
  exact specR_returnI _ 1 rfl (fun t ht => ⟨H3, (hp1.trans hp2).trans hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `natOpDeps` and `natOpDepsStored` at the pushed environment -/

def fNd := ofString "natOpDepsAt"
def npdLocals : List MlS := [npW, npD, npE, npF]

/-- A dependency `g` (in `x`) stored at the pushed environment: the definition's own name, or found. -/
def chkP (C : Ctx) (x : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  envFindP C npW (vv x)
  (.ite (.op .or [.cmp .equal (vv x) (vv npN), .cmp .notEqual (vv npW) (.const 0)]) k (.return (.const 0)))


/-- The grounds at the pins `is`, each loaded into `npE` and checked. -/
def chkL (C : Ctx) : List Nat → ProgHOL 64 → ProgHOL 64
  | [], k => k
  | i :: is, k => ldPin C npE i (chkP C npE (chkL C is k))

/-- The seven structural operations' grounds, by the operation's pin (`natOpDeps`); any other name stops. -/
def ndBody (C : Ctx) : ProgHOL 64 := prologue npdLocals
  (ldPin C npD PIN_NAT_PRED (.ite (.cmp .equal (vv npN) (vv npD)) (chkP C npD (.return (.const 1)))
  (ldPin C npD PIN_NAT_ADD (.ite (.cmp .equal (vv npN) (vv npD)) (chkP C npD (.return (.const 1)))
  (ldPin C npD PIN_NAT_SUB (.ite (.cmp .equal (vv npN) (vv npD))
    (ldPin C npE PIN_NAT_PRED (chkP C npE (chkP C npD (.return (.const 1)))))
  (ldPin C npD PIN_NAT_MUL (.ite (.cmp .equal (vv npN) (vv npD))
    (ldPin C npE PIN_NAT_ADD (chkP C npE (chkP C npD (.return (.const 1)))))
  (ldPin C npD PIN_NAT_POW (.ite (.cmp .equal (vv npN) (vv npD))
    (ldPin C npE PIN_NAT_ADD (ldPin C npF PIN_NAT_MUL (chkP C npE (chkP C npF (chkP C npD (.return (.const 1)))))))
  (ldPin C npD PIN_NAT_BEQ (.ite (.cmp .equal (vv npN) (vv npD)) (chkP C npD (.return (.const 1)))
  (ldPin C npD PIN_NAT_BLE (.ite (.cmp .equal (vv npN) (vv npD)) (chkP C npD (.return (.const 1)))
    (ldPin C npD PIN_NAT_DIV (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_PRED, PIN_NAT_SUB, PIN_NAT_BLE, PIN_NAT_DIV] (.return (.const 1)))
    (ldPin C npD PIN_NAT_MOD (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_PRED, PIN_NAT_SUB, PIN_NAT_BLE, PIN_NAT_MOD] (.return (.const 1)))
    (ldPin C npD PIN_NAT_GCD (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_BLE, PIN_NAT_MOD, PIN_NAT_GCD] (.return (.const 1)))
    (ldPin C npD PIN_NAT_LAND (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_ADD, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_LAND] (.return (.const 1)))
    (ldPin C npD PIN_NAT_LOR (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_ADD, PIN_NAT_SUB, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_LOR] (.return (.const 1)))
    (ldPin C npD PIN_NAT_XOR (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_ADD, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_XOR] (.return (.const 1)))
    (ldPin C npD PIN_NAT_SHIFT_LEFT (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_SUB, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_SHIFT_LEFT] (.return (.const 1)))
    (ldPin C npD PIN_NAT_SHIFT_RIGHT (.ite (.cmp .equal (vv npN) (vv npD)) (chkL C [PIN_NAT_SUB, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_SHIFT_RIGHT] (.return (.const 1)))
    hang))))))))))))))))))))))))))))))

/-- `natOpDeps` off the pin table. -/
def depsOf (P : Array NIdx) (c : NIdx) : List NIdx :=
  let pr := P[PIN_NAT_PRED]!; let ad := P[PIN_NAT_ADD]!; let su := P[PIN_NAT_SUB]!; let mu := P[PIN_NAT_MUL]!; let po := P[PIN_NAT_POW]!; let be := P[PIN_NAT_BEQ]!
  let bl := P[PIN_NAT_BLE]!; let di := P[PIN_NAT_DIV]!; let mo := P[PIN_NAT_MOD]!; let gc := P[PIN_NAT_GCD]!; let la := P[PIN_NAT_LAND]!; let lo := P[PIN_NAT_LOR]!
  let xo := P[PIN_NAT_XOR]!; let sl := P[PIN_NAT_SHIFT_LEFT]!; let sr := P[PIN_NAT_SHIFT_RIGHT]!
  if c == pr then [pr] else if c == ad then [ad] else if c == su then [pr, su] else if c == mu then [ad, mu]
  else if c == po then [ad, mu, po] else if c == be then [be] else if c == bl then [bl]
  else if c == di then [pr, su, bl, di] else if c == mo then [pr, su, bl, mo] else if c == gc then [bl, mo, gc]
  else if c == la then [ad, mu, bl, di, mo, la] else if c == lo then [ad, su, mu, bl, di, mo, lo]
  else if c == xo then [ad, mu, bl, di, mo, xo] else if c == sl then [su, mu, bl, sl]
  else if c == sr then [su, bl, di, sr] else []

theorem ite_run {α : Type} {p : Prop} [Decidable p] {a b : α} {m : AM α} {s : AState} (h : m s = .ok (b, s)) :
    (if p then pure a else m) s = .ok (if p then a else b, s) := by
  split
  · rfl
  · exact h

theorem natOpDeps_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (c : NIdx) :
    natOpDeps c s = .ok (depsOf C.pins.names c, s) := by
  unfold natOpDeps
  iterate 15 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  unfold depsOf
  simp only []
  repeat apply ite_run
  rfl

section
variable {σ : Type}

theorem or_bw' (a b : Bool) : (boolW a ||| boolW b) = boolW (a || b) := by cases a <;> cases b <;> decide

/-- **One ground** (`chkP`). -/
theorem chk_spec {C : Ctx} (hok : CtxOK C)
    (hmg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hmp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {k : ProgHOL 64} {R : Bool → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (g : NIdx) (gx : Γ.get x = some (Enc.idxW g)) (ci : IConstantInfo)
    (gN : Γ.get npN = some (Enc.idxW ci.name)) (gKb : Γ.get lKb = some C.KB) (hD : npW ∈ D)
    (hxW : x ≠ npW) (hNW : npN ≠ npW) (rest : List NIdx)
    (hk : ∀ w, SpecR (Inv C s ((npW, w) :: Γ) [] D) k s (natOpDepsStored (C.fe.push ci) rest) R)
    (hr : ∀ w, SpecR (Inv C s ((npW, w) :: Γ) [] D) (.return (.const 0)) s (pure false) R) :
    SpecR (Inv C s Γ M D) (chkP C x k) s (natOpDepsStored (C.fe.push ci) (g :: rest)) R := by
  unfold chkP
  refine specR_envFindI hok hmg hmp npW (vv x) g hD (by simp [sev, gx]) gKb ?_
  have gx' : ∀ w : BitVec 64, Env.get ((npW, w) :: Γ) x = some (Enc.idxW g) := by
    intro w; simp [Env.get_cons, hxW, gx]
  have gN' : ∀ w : BitVec 64, Env.get ((npW, w) :: Γ) npN = some (Enc.idxW ci.name) := by
    intro w; simp [Env.get_cons, hNW, gN]
  simp only [natOpDepsStored]
  rw [IFEnv.find?_push]
  by_cases e : ci.name = g
  · subst e
    simp only [beq_self_eq_true, ite_true]
    refine specR_ifI _ (boolW true ||| boolW (optWG id C.envM[ci.name]? != 0))
      (by simp only [sev, sev_vv, gx', gN', Env.get_cons, ite_true, Option.bind_some]
          simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW])
      (fun _ => hk _) (fun h => absurd h (by rw [or_bw', Bool.true_or]; decide))
  · have e' : (ci.name == g) = false := by simp [e]
    rw [ite_eq_right (by simp [e'])]
    have hrel := find_rel hok g
    revert hrel
    rcases hfind : C.fe.find? g with _ | cig
    · intro hrel; simp only at hrel
      rw [hrel]
      refine specR_ifI _ 0 ?_ (fun h => absurd rfl h) (fun _ => hr _)
      simp only [sev, sev_vv, gx', gN', Env.get_cons, ite_true, Option.bind_some]
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, optWG, Ne.symm e]
      intro h; exact e (idxW_inj h).symm
    · intro ⟨o, hm, hci⟩
      rw [hm]
      refine specR_atEntry fun t ht => ?_
      have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
      refine specR_ifI _ 1 ?_ (fun _ => hk _) (fun h => absurd h (by decide))
      simp only [sev, sev_vv, gx', gN', Env.get_cons, ite_true, Option.bind_some]
      have hne : ecell C o + 1#64 ≠ 0#64 := ecell_succ_ne hok hoE
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, optWG, hne]
      split <;> decide

theorem nd_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ npdLocals → (ctxEnv C ++ [npN].zip vals).get x = none :=
  Knot.params_none C npdLocals [npN] vals (by decide) (by decide)

theorem eqb_w (a b : NIdx) (h : boolW (a == b) ≠ 0) : (a == b) = true := by
  cases e : (a == b) <;> simp_all [boolW]

theorem eqb_w' (a b : NIdx) (h : boolW (a == b) = 0) : (a == b) = false := by
  cases e : (a == b) <;> simp_all [boolW]

/-- A run of grounds (`chkL`). -/
theorem chkL_spec (C : Ctx) (hok : CtxOK C) (hc : NlCodes C) (s : AState) (ci : IConstantInfo) :
    ∀ (is : List Nat) (Γ : Env), (∀ i ∈ is, i < pinCount) → Γ.get npN = some (Enc.idxW ci.name) →
      Γ.get lKb = some C.KB →
      SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ npdLocals)) (chkL C is (.return (.const 1))) s
        (natOpDepsStored (C.fe.push ci) (is.map (fun i => C.pins.names[i]!))) (PostB C)
  | [], Γ, _, _, _ => specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | i :: is, Γ, hi, gN, gKb => by
    unfold chkL ldPin
    refine specR_envLoadI npE _ (C.PO + i) _ (by decide) rfl (pin_cell hok i (hi i (by simp))) ?_
    refine chk_spec hok hc.mg hc.mp npE _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get_cons, gN])
      (by simp +decide [Env.get_cons, gKb]) (by decide) (by decide) (by decide) _
      (fun w => chkL_spec C hok hc s ci is _ (fun j hj => hi j (by simp [hj])) (by simp +decide [Env.get_cons, gN])
        (by simp +decide [Env.get_cons, gKb]))
      (fun w => specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩))

/-- **`natOpDeps` then `natOpDepsStored`** at the environment with the definition `ci` pushed. -/
theorem nd_spec (C : Ctx) (hok : CtxOK C) (hc : NlCodes C) (s : AState) (ci : IConstantInfo) :
    SpecR (σ := σ) (Pre C s [(npN, Enc.idxW ci.name)]) (ndBody C) s
      (natOpDeps ci.name >>= natOpDepsStored (C.fe.push ci)) (PostB C) := by
  refine specR_prologue (postB_locals C) (nd_none C [Enc.idxW ci.name]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (natOpDeps_run hok ht0.sr.pins ci.name) ?_
  have hret : ∀ (Γ' : Env) (H' : List (BitVec 64)), C.H <+: H' →
      SpecR (σ := σ) (Inv (ctxH C H') s Γ' [] (ctxLocals ++ npdLocals)) (.return (.const 0)) s (pure false) (PostB C) :=
    fun Γ' H' hp => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  have hret1 : ∀ (Γ' : Env),
      SpecR (σ := σ) (Inv C s Γ' [] (ctxLocals ++ npdLocals)) (.return (.const 1)) s
        (natOpDepsStored (C.fe.push ci) []) (PostB C) :=
    fun Γ' => specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  have hret0 := fun Γ' => hret Γ' C.H (List.prefix_refl _)
  have pc := fun i (hi : i < pinCount) => pin_cell hok i hi
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_PRED) _ (by decide) rfl (pc PIN_NAT_PRED (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_PRED]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h14 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, Bool.false_eq_true, ite_false, e, ite_true]
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e14 := eqb_w' _ _ h14
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_ADD) _ (by decide) rfl (pc PIN_NAT_ADD (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_ADD]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h15 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, Bool.false_eq_true, ite_false, e, ite_true]
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e15 := eqb_w' _ _ h15
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_SUB) _ (by decide) rfl (pc PIN_NAT_SUB (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_SUB]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h16 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, Bool.false_eq_true, ite_false, e, ite_true]
    refine specR_envLoadI npE _ (C.PO + PIN_NAT_PRED) _ (by decide) rfl (pc PIN_NAT_PRED (by decide)) ?_
    refine chk_spec hok hc.mg hc.mp npE _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w1 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e16 := eqb_w' _ _ h16
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_MUL) _ (by decide) rfl (pc PIN_NAT_MUL (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_MUL]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h17 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, Bool.false_eq_true, ite_false, e, ite_true]
    refine specR_envLoadI npE _ (C.PO + PIN_NAT_ADD) _ (by decide) rfl (pc PIN_NAT_ADD (by decide)) ?_
    refine chk_spec hok hc.mg hc.mp npE _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w1 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e17 := eqb_w' _ _ h17
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_POW) _ (by decide) rfl (pc PIN_NAT_POW (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_POW]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h18 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, Bool.false_eq_true, ite_false, e, ite_true]
    refine specR_envLoadI npE _ (C.PO + PIN_NAT_ADD) _ (by decide) rfl (pc PIN_NAT_ADD (by decide)) ?_
    refine specR_envLoadI npF _ (C.PO + PIN_NAT_MUL) _ (by decide) rfl (pc PIN_NAT_MUL (by decide)) ?_
    refine chk_spec hok hc.mg hc.mp npE _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    refine chk_spec hok hc.mg hc.mp npF _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w1 => ?_) (fun _ => hret0 _)
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w2 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e18 := eqb_w' _ _ h18
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_BEQ) _ (by decide) rfl (pc PIN_NAT_BEQ (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_BEQ]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h19 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, Bool.false_eq_true, ite_false, e, ite_true]
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e19 := eqb_w' _ _ h19
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_BLE) _ (by decide) rfl (pc PIN_NAT_BLE (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_BLE]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h20 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, Bool.false_eq_true, ite_false, e, ite_true]
    refine chk_spec hok hc.mg hc.mp npD _ (by simp +decide [Env.get]) ci (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (by decide) (by decide) _ (fun w0 => ?_) (fun _ => hret0 _)
    exact hret1 _

  have e20 := eqb_w' _ _ h20
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_DIV) _ (by decide) rfl (pc PIN_NAT_DIV (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_DIV]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h21 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_PRED, PIN_NAT_SUB, PIN_NAT_BLE, PIN_NAT_DIV] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e21 := eqb_w' _ _ h21
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_MOD) _ (by decide) rfl (pc PIN_NAT_MOD (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_MOD]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h22 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_PRED, PIN_NAT_SUB, PIN_NAT_BLE, PIN_NAT_MOD] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e22 := eqb_w' _ _ h22
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_GCD) _ (by decide) rfl (pc PIN_NAT_GCD (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_GCD]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h23 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, e22, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_BLE, PIN_NAT_MOD, PIN_NAT_GCD] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e23 := eqb_w' _ _ h23
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_LAND) _ (by decide) rfl (pc PIN_NAT_LAND (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_LAND]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h24 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_ADD, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_LAND] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e24 := eqb_w' _ _ h24
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_LOR) _ (by decide) rfl (pc PIN_NAT_LOR (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_LOR]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h25 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_ADD, PIN_NAT_SUB, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_LOR] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e25 := eqb_w' _ _ h25
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_XOR) _ (by decide) rfl (pc PIN_NAT_XOR (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_XOR]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h26 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_ADD, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_XOR] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e26 := eqb_w' _ _ h26
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_SHIFT_LEFT) _ (by decide) rfl (pc PIN_NAT_SHIFT_LEFT (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_SHIFT_LEFT]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h27 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_SUB, PIN_NAT_MUL, PIN_NAT_BLE, PIN_NAT_SHIFT_LEFT] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e27 := eqb_w' _ _ h27
  refine specR_envLoadI npD _ (C.PO + PIN_NAT_SHIFT_RIGHT) _ (by decide) rfl (pc PIN_NAT_SHIFT_RIGHT (by decide)) ?_
  refine specR_ifI _ (boolW (ci.name == C.pins.names[PIN_NAT_SHIFT_RIGHT]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h28 => ?_)
  · have e := eqb_w _ _ h
    simp only [depsOf, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, Bool.false_eq_true, ite_false, e, ite_true]
    exact chkL_spec C hok hc s ci [PIN_NAT_SUB, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_SHIFT_RIGHT] _ (by decide) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
  have e28 := eqb_w' _ _ h28
  exact specR_hangI

end

/-! ## The `Bool` constructors' conjunct of `natOpGuard` -/

def fNb := ofString "natOpBoolAt"
def npbLocals : List MlS := [npA, npW, npQ, npP, npL, npT, npD, npE, npR, npG]

/-- A `Bool` constructor (pin `i`) stored level-free at the type `Bool` (`boolCtorOk`); the definition's own
name stops. -/
def bcStep (C : Ctx) (i : Nat) (k : ProgHOL 64) : ProgHOL 64 :=
  ldPin C npA i
  (.ite (.cmp .equal (vv npA) (vv npN)) hang
  (envFindP C npW (vv npA)
  (.ite (.cmp .equal (vv npW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local npQ (.op .sub [vv npW, .const 1]))
  (.seq (.assign .local npP (.load .one (.op .add [vv npQ, .const 16])))
  (.seq (.assign .local npL (.load .one (vv npP)))
  (.seq (.assign .local npT (.load .one (.op .add [vv npQ, .const 24])))
  (.ite (.cmp .notEqual (vv npL) (.const 0)) (.return (.const 0))
  (ldPin C npD PIN_BOOL
  (.seq (.assign .local npE (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (.seq (.call (some (some (.local, npR), none)) fInternConst [vv npD, vv npE])
  (.ite (.cmp .notEqual (vv npT) (vv npR)) (.return (.const 0)) k))))))))))))

def nbBody (C : Ctx) : ProgHOL 64 := prologue npbLocals
  (ldPin C npD PIN_NAT_BEQ (ldPin C npE PIN_NAT_BLE
  (.seq (.assign .local npG (.op .or [.cmp .equal (vv npN) (vv npD), .cmp .equal (vv npN) (vv npE)]))
  (.ite (.cmp .equal (vv npG) (.const 0))
    (.seq (.call (some (some (.local, npR), none)) fPim [vv npN, (.const (BitVec.ofNat 64 PIN_NAT_DIV)), (.const (BitVec.ofNat 64 (PIN_NAT_SHIFT_RIGHT + 1)))])
      (.ite (.cmp .notEqual (vv npR) (.const 0))
        (bcStep C PIN_BOOL_TRUE (bcStep C PIN_BOOL_FALSE (.return (.const 1)))) (.return (.const 1))))
    (bcStep C PIN_BOOL_TRUE (bcStep C PIN_BOOL_FALSE (.return (.const 1))))))))

theorem divModNames_run' {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    natDivModNames s = .ok ((List.range' PIN_NAT_DIV 8).map (fun i => C.pins.names[i]!), s) := by
  exact natDivModNames_run hok hp

theorem rangeL_contains' (C : Ctx) (i n : Nat) (x : NIdx) :
    ((List.range' i n).map (fun j => C.pins.names[j]!)).contains x = pinIn C i (i + n) x := by
  unfold pinIn
  rw [show i + n - i = n by omega]
  induction (List.range' i n) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.contains_cons, List.any_cons, ih]

section
variable {σ : Type}

/-- One `Bool` constructor (`bcStep`). -/
theorem bc_step (ra : ConPanqueque.Hash.RuntimeAssumptions) (C0 : Ctx) (hok0 : CtxOK C0) (hc : NlCodes C0)
    (i : Nat) (hi : i < pinCount) (ci0 : IConstantInfo)
    (H : List (BitVec 64)) (hH : C0.H <+: H) (s : AState) (Γ0 : Env)
    (gN : Γ0.get npN = some (Enc.idxW ci0.name)) (gKb : Γ0.get lKb = some C0.KB)
    (k : ProgHOL 64) (K : AM Bool)
    (hk : ∀ H' s' Γ', H <+: H' → Γ'.get npN = some (Enc.idxW ci0.name) → Γ'.get lKb = some C0.KB →
      SpecR (σ := σ) (Inv (ctxH C0 H') s' Γ' [] (ctxLocals ++ npbLocals)) k s' K (PostB C0)) :
    SpecR (σ := σ) (Inv (ctxH C0 H) s Γ0 [] (ctxLocals ++ npbLocals)) (bcStep C0 i k) s
      (pinAt i >>= fun a => (match (C0.fe.push ci0).find? a with
          | some ci => boolCtorOk ci
          | none => pure false) >>= fun b => if (!b) = true then pure false else K)
      (PostB C0) := by
  have hok := ctxOK_H hok0 H
  have hret : ∀ (Γ' : Env) (s' : AState) (H' : List (BitVec 64)), C0.H <+: H' →
      SpecR (σ := σ) (Inv (ctxH C0 H') s' Γ' [] (ctxLocals ++ npbLocals)) (.return (.const 0)) s' (pure false) (PostB C0) :=
    fun Γ' s' H' hp => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  unfold bcStep ldPin
  refine specR_pinAtI hok i hi npA (by decide) ?_
  generalize (ctxH C0 H).pins.names[i]'(by rw [hok.pinsRel.1]; exact hi) = a
  refine specR_ifI _ (boolW (a == ci0.name)) (by simp +decide [sev, Env.get, gN]; exact eqIdx_w' _ _)
    (fun h => specR_hangI) (fun h => ?_)
  have e : (ci0.name == a) = false := by
    cases e : (a == ci0.name) <;> simp_all [boolW]
    intro h'; exact e h'.symm
  rw [IFEnv.find?_push, ite_eq_right (by simp [e])]
  refine specR_envFindI hok hc.mg hc.mp npW (vv npA) a (by decide) (by simp) (by simp +decide [Env.get, gKb]; rfl) ?_
  have hrel := find_rel hok a
  revert hrel
  rcases hfind : (ctxH C0 H).fe.find? a with _ | ci
  · intro hrel; simp only at hrel
    rw [hrel]
    have hf0 : C0.fe.find? a = none := hfind
    rw [hf0]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hret _ s H hH
  intro ⟨o, hm, hci⟩
  rw [hm]
  have hf0 : C0.fe.find? a = some ci := hfind
  rw [hf0]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < (ctxH C0 H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI npQ _ (ecell (ctxH C0 H) o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub _ o) ?_
  obtain ⟨ol, hlw, hblk⟩ : ∃ ol, (ctxH C0 H).EH[o + 2]? = some ((ctxH C0 H).EB + BitVec.ofNat 64 (8 * ol)) ∧
      EBlk (ctxH C0 H).EH ol (ci.toConstantVal.levelParams.map Enc.idxW) := by
    obtain ⟨-, ⟨w, hw, ol, rfl, he⟩, -⟩ := hci.1
    exact ⟨ol, by rw [show o + 2 = o + 1 + 1 by omega]; exact hw, he⟩
  refine specR_envLoadI npP (.op .add [vv npQ, .const 16]) (o + 2) _ (by decide)
    (by simp +decide [sev, vv]; exact UD.ecell_add16 _ o) hlw ?_
  have hl0 : (ctxH C0 H).EH[ol]? = some (BitVec.ofNat 64 ci.toConstantVal.levelParams.length) := by
    have := hblk.1; simpa using this
  refine specR_envLoadI npL (vv npP) ol _ (by decide) (by simp; rfl) hl0 ?_
  obtain ⟨-, -, hty⟩ := hci.1
  refine specR_envLoadI npT (.op .add [vv npQ, .const 24]) (o + 3) _ (by decide)
    (by simp +decide [sev, vv]; exact ecell_add24 _ o) (by simpa using hty) ?_
  have hlp : ci.toConstantVal.levelParams.length < 2 ^ 61 := by
    have := eblk_small hok ht.sr (show EBlk (ctxH C0 H).EH ol (ci.toConstantVal.levelParams.map Enc.idxW) from hblk)
    simpa using this
  simp only [boolCtorOk]
  refine specR_ifI _ (boolW (!ci.toConstantVal.levelParams.isEmpty))
    (by simp +decide [sev, Env.get]; exact notEmpty_w _ (by omega)) (fun h => ?_) (fun h => ?_)
  · have he : ci.toConstantVal.levelParams.isEmpty = false := by
      cases e : ci.toConstantVal.levelParams.isEmpty <;> simp_all [boolW]
    rw [ite_eq_right (by simp [he])]
    exact hret _ s H hH
  have he : ci.toConstantVal.levelParams.isEmpty = true := by
    cases e : ci.toConstantVal.levelParams.isEmpty <;> simp_all [boolW]
  rw [ite_eq_left he]
  simp only [boolName, pinBool, constE, emptyLevels, bind_assoc]
  refine specR_pinAtI hok PIN_BOOL (by decide) npD (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 (ctxH C0 H).pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) npE (by decide) ?_
  refine ILP.callE_spec npR fInternConst [lEn, lEus] [vv npD, vv npE] constBody
    [_, Enc.idxW (ctxH C0 H).pins.emptyLevels] (by decide) rfl (by decide) hc.ic
    ⟨by first | (simp <;> rfl) | rfl, by first | (simp <;> rfl) | rfl, trivial⟩
    (by exact const_body_spec ra (ctxH C0 H) hok s _ _) (fun bc s1 => ?_)
  refine specR_ifI _ (boolW (!(ci.toConstantVal.type == bc)))
    (by simp +decide [sev, Env.get]; exact neIdx_w _ _) (fun h => ?_) (fun h => ?_)
  · have he : (ci.toConstantVal.type == bc) = false := by
      cases e : (ci.toConstantVal.type == bc) <;> simp_all [boolW]
    simp only [he, pure_bind, Bool.not_false, ite_true]
    exact hret _ s1 H hH
  · have he : (ci.toConstantVal.type == bc) = true := by
      cases e : (ci.toConstantVal.type == bc) <;> simp_all [boolW]
    simp only [he, pure_bind, Bool.not_true, Bool.false_eq_true, ite_false]
    exact hk H s1 _ (List.prefix_refl _) (by simp +decide [Env.get, gN]) (by simp +decide [Env.get, gKb])

theorem bind_fun_congr {α β : Type} (m : AM α) (f g : α → AM β) (h : ∀ a, f a = g a) (s : AState) :
    (m >>= f) s = (m >>= g) s := by rw [funext h]

/-- `natOpGuard`'s `Bool` constructors' conjunct. -/
def boolPart (fe : IFEnv) (c : NIdx) : AM Bool := do
  let be ← natBeqName
  let bl ← natBleName
  let dm ← natDivModNames
  if c == be || c == bl || dm.contains c then do
    let bt ← boolTrueName
    let okT ←
      match fe.find? bt with
      | some ci => boolCtorOk ci
      | none => pure false
    if !okT then pure false else do
      let bf ← boolFalseName
      match fe.find? bf with
      | some ci => boolCtorOk ci
      | none => pure false
  else pure true

theorem natOpGuard_eq (fe : IFEnv) (c : NIdx) :
    natOpGuard fe c = (do
      if !(← natLitSupported fe) then pure false else do
        let deps ← natOpDeps c
        if !(← natOpDepsStored fe deps) then pure false else boolPart fe c) := rfl

theorem nb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ npbLocals → (ctxEnv C ++ [npN].zip vals).get x = none :=
  Knot.params_none C npbLocals [npN] vals (by decide) (by decide)

/-- **The `Bool` constructors' conjunct** at the environment with the definition `ci` pushed. -/
theorem nb_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NlCodes C) (s : AState)
    (ci : IConstantInfo) :
    SpecR (σ := σ) (Pre C s [(npN, Enc.idxW ci.name)]) (nbBody C) s (boolPart (C.fe.push ci) ci.name) (PostB C) := by
  refine specR_prologue (postB_locals C) (nb_none C [Enc.idxW ci.name]) ?_
  unfold boolPart
  simp only [natBeqName, natBleName, pinNatBeq, pinNatBle, boolTrueName, boolFalseName, pinBoolTrue, pinBoolFalse]
  unfold ldPin
  refine specR_pinAtI hok PIN_NAT_BEQ (by decide) npD (by decide) ?_
  refine specR_pinAtI hok PIN_NAT_BLE (by decide) npE (by decide) ?_
  generalize C.pins.names[PIN_NAT_BEQ]'(by rw [hok.pinsRel.1]; decide) = be
  generalize C.pins.names[PIN_NAT_BLE]'(by rw [hok.pinsRel.1]; decide) = bl
  refine specR_assignI npG _ (boolW (ci.name == be || ci.name == bl)) (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; rw [eqIdx_w', eqIdx_w', or_bw']) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (divModNames_run' hok ht0.sr.pins) ?_
  rw [rangeL_contains']
  refine specR_ifI _ (boolW (!(ci.name == be || ci.name == bl))) (by simp +decide [sev, Env.get, -Bool.not_or]; exact eqz_w _)
    (fun h => ?_) (fun h => ?_)
  · -- neither `beq` nor `ble`: a `div`/`mod` name stops
    have e : (ci.name == be || ci.name == bl) = false := by
      cases e : (ci.name == be || ci.name == bl) <;> simp_all [boolW]
    rw [e, Bool.false_or]
    refine specR_callPure (C := C) npR fPim pmParams [vv npN, (.const (BitVec.ofNat 64 PIN_NAT_DIV)), (.const (BitVec.ofNat 64 (PIN_NAT_SHIFT_RIGHT + 1)))] (pimBody C)
      [Enc.idxW ci.name, BitVec.ofNat 64 PIN_NAT_DIV, BitVec.ofNat 64 (PIN_NAT_SHIFT_RIGHT + 1)] (pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) ci.name) (by decide) rfl (by decide) hc.pim
      ⟨(by simp +decide [Env.get, ctxEnv]), rfl, rfl, trivial⟩ (PostB C) (fun b w _ _ => w = boolW b)
      (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
        (pim_spec C hok hc.pim s ci.name (PIN_NAT_SHIFT_RIGHT + 1) (by decide) _ PIN_NAT_DIV C.H (List.prefix_refl _) rfl (by decide)))
      (fun w H3 hp3 hw => ?_)
    subst hw
    refine specR_ifI _ (boolW (pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) ci.name)) (by simp +decide [sev, Env.get]; exact nez_b _)
      (fun h => ?_) (fun h => ?_)
    · have e2 : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) ci.name = true := by
        cases e2 : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) ci.name <;> simp_all [boolW]
      rw [show PIN_NAT_DIV + 8 = PIN_NAT_SHIFT_RIGHT + 1 from rfl, e2, ite_eq_left rfl]
      have hok3 := ctxOK_H hok H3
      refine specR_congr (m' := pinAt PIN_BOOL_TRUE >>= fun a => (match (C.fe.push ci).find? a with
        | some ci => boolCtorOk ci
        | none => pure false) >>= fun b => if (!b) = true then pure false else (do
          let bf ← pinAt PIN_BOOL_FALSE
          match (C.fe.push ci).find? bf with
          | some ci => boolCtorOk ci
          | none => pure false)) (bind_fun_congr _ _ _ (fun a => by cases (C.fe.push ci).find? a <;> rfl) s) ?_
      refine bc_step ra C hok hc PIN_BOOL_TRUE (by decide) ci H3 hp3 s _
        (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) _ _ (fun H1 s1 Γ1 hp1 g1 g2 => ?_)
      refine specR_congr (m' := pinAt PIN_BOOL_FALSE >>= fun a => (match (C.fe.push ci).find? a with
        | some ci => boolCtorOk ci
        | none => pure false) >>= fun b => if (!b) = true then pure false else pure true) (by simp only [bif_bind_true]) ?_
      refine bc_step ra C hok hc PIN_BOOL_FALSE (by decide) ci H1 (hp3.trans hp1) s1 _ g1 g2 _ _ (fun H2 s2 Γ2 hp2 _ _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨H2, hp3.trans (hp1.trans hp2), rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have e2 : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) ci.name = false := by
      cases e2 : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) ci.name <;> simp_all [boolW]
    rw [show PIN_NAT_DIV + 8 = PIN_NAT_SHIFT_RIGHT + 1 from rfl, e2]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H3, hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · have e : (ci.name == be || ci.name == bl) = true := by
      cases e : (ci.name == be || ci.name == bl) <;> simp_all [boolW]
    simp only [e, Bool.true_or, ite_true]
    refine specR_congr (m' := pinAt PIN_BOOL_TRUE >>= fun a => (match (C.fe.push ci).find? a with
      | some ci => boolCtorOk ci
      | none => pure false) >>= fun b => if (!b) = true then pure false else (do
        let bf ← pinAt PIN_BOOL_FALSE
        match (C.fe.push ci).find? bf with
        | some ci => boolCtorOk ci
        | none => pure false)) (bind_fun_congr _ _ _ (fun a => by cases (C.fe.push ci).find? a <;> rfl) s) ?_
    refine bc_step ra C hok hc PIN_BOOL_TRUE (by decide) ci C.H (List.prefix_refl _) s _
      (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) _ _ (fun H1 s1 Γ1 hp1 g1 g2 => ?_)
    refine specR_congr (m' := pinAt PIN_BOOL_FALSE >>= fun a => (match (C.fe.push ci).find? a with
      | some ci => boolCtorOk ci
      | none => pure false) >>= fun b => if (!b) = true then pure false else pure true) (by simp only [bif_bind_true]) ?_
    refine bc_step ra C hok hc PIN_BOOL_FALSE (by decide) ci H1 hp1 s1 _ g1 g2 _ _ (fun H2 s2 Γ2 hp2 _ _ => ?_)
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H2, hp1.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `natOpCod` and `natOpTyPinned` at the pushed environment -/

theorem ncod_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ncodLocals → (ctxEnv C ++ [npN, npX].zip vals).get x = none :=
  Knot.params_none C ncodLocals [npN, npX] vals (by decide) (by decide)

section
variable {σ : Type}

/-- **`natOpCod`** at the environment with the definition `ci` pushed. -/
theorem ncod_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NlCodes C) (s : AState)
    (ci : IConstantInfo) (e : EIdx) :
    SpecR (σ := σ) (Pre C s [(npN, Enc.idxW ci.name), (npX, Enc.idxW e)]) (ncodBody C) s
      (natOpCod (C.fe.push ci) ci.name e) (PostB C) := by
  refine specR_prologue (postB_locals C) (ncod_none C [Enc.idxW ci.name, Enc.idxW e]) ?_
  unfold natOpCod
  simp only [natBeqName, natBleName, pinNatBeq, pinNatBle, boolName, pinBool, constE, emptyLevels, pinNat,
    bind_assoc]
  unfold ldPin
  refine specR_pinAtI hok PIN_NAT_BEQ (by decide) npD (by decide) ?_
  refine specR_pinAtI hok PIN_NAT_BLE (by decide) npE (by decide) ?_
  generalize C.pins.names[PIN_NAT_BEQ]'(by rw [hok.pinsRel.1]; decide) = be
  generalize C.pins.names[PIN_NAT_BLE]'(by rw [hok.pinsRel.1]; decide) = bl
  refine specR_ifI _ (boolW (ci.name == be || ci.name == bl))
    (by simp +decide [sev, Env.get, ctxEnv]; rw [eqIdx_w', eqIdx_w', or_bw']) (fun h => ?_) (fun h => ?_)
  · have hb : (ci.name == be || ci.name == bl) = true := by
      cases e : (ci.name == be || ci.name == bl) <;> simp_all [boolW]
    rw [ite_eq_left hb]
    refine specR_pinAtI hok PIN_BOOL (by decide) npA (by decide) ?_
    refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
      (pin_emptyLevels_cell hok) npG (by decide) ?_
    refine ILP.callE_spec npR fInternConst [lEn, lEus] [vv npA, vv npG] constBody
      [_, Enc.idxW C.pins.emptyLevels] (by decide) rfl (by decide) hc.ic
      ⟨by first | (simp <;> rfl) | rfl, by first | (simp <;> rfl) | rfl, trivial⟩
      (by exact const_body_spec ra C hok s _ _) (fun bc s1 => ?_)
    generalize C.pins.names[PIN_BOOL]'(by rw [hok.pinsRel.1]; decide) = bn
    refine specR_ifI _ (boolW (!(e == bc))) (by simp +decide [sev, Env.get, ctxEnv]; exact neIdx_w _ _)
      (fun h => ?_) (fun h => ?_)
    · have he : (e == bc) = false := by cases h' : (e == bc) <;> simp_all [boolW]
      simp only [bne, he, Bool.not_false, ite_true]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have he : (e == bc) = true := by cases h' : (e == bc) <;> simp_all [boolW]
    simp only [bne, he, Bool.not_true, Bool.false_eq_true, ite_false]
    refine specR_ifI _ (boolW (bn == ci.name)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
      (fun _ => specR_hangI) (fun h => ?_)
    have e2 : (ci.name == bn) = false := by
      cases e2 : (bn == ci.name) <;> simp_all [boolW]
      intro h'; exact e2 h'.symm
    rw [IFEnv.find?_push, ite_eq_right (by simp [e2])]
    refine specR_envFindI hok hc.mg hc.mp npW (vv npA) bn (by decide) (by simp +decide) (by simp +decide [Env.get, ctxEnv]) ?_
    have hrel := find_rel hok bn
    revert hrel
    rcases hfind : C.fe.find? bn with _ | cb
    · intro hrel; simp only at hrel
      rw [hrel]
      refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    intro ⟨o, hm, hci⟩
    rw [hm]
    refine specR_atEntry fun t ht => ?_
    have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI npQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub _ o) ?_
    obtain ⟨ol, hlw, hblk⟩ : ∃ ol, C.EH[o + 2]? = some (C.EB + BitVec.ofNat 64 (8 * ol)) ∧
        EBlk C.EH ol (cb.toConstantVal.levelParams.map Enc.idxW) := by
      obtain ⟨-, ⟨w, hw, ol, rfl, he⟩, -⟩ := hci.1
      exact ⟨ol, by rw [show o + 2 = o + 1 + 1 by omega]; exact hw, he⟩
    refine specR_envLoadI npP (.op .add [vv npQ, .const 16]) (o + 2) _ (by decide)
      (by simp +decide [sev, vv]; exact UD.ecell_add16 _ o) hlw ?_
    have hl0 : C.EH[ol]? = some (BitVec.ofNat 64 cb.toConstantVal.levelParams.length) := by
      have := hblk.1; simpa using this
    refine specR_envLoadI npL (vv npP) ol _ (by decide) (by simp; rfl) hl0 ?_
    obtain ⟨-, -, hty⟩ := hci.1
    refine specR_envLoadI npT (.op .add [vv npQ, .const 24]) (o + 3) _ (by decide)
      (by simp +decide [sev, vv]; exact ecell_add24 _ o) (by simpa using hty) ?_
    have hlp : cb.toConstantVal.levelParams.length < 2 ^ 61 := by
      have := eblk_small hok ht.sr (show EBlk C.EH ol (cb.toConstantVal.levelParams.map Enc.idxW) from hblk)
      simpa using this
    refine specR_congr (m' := (do let s1 ← sortOne; pure (cb.toConstantVal.levelParams.isEmpty &&
      cb.toConstantVal.type == s1)) >>= fun b => pure b) (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := C) npR fLss lsParams [vv npL, vv npT] (lssBody C)
      [BitVec.ofNat 64 cb.toConstantVal.levelParams.length, Enc.idxW cb.toConstantVal.type] (by decide) rfl
      (by decide) hc.ss ⟨by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩
      (PostB C) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lsParams _ rfl hlk)
        (lss_spec C hok s1 _ (by omega) _))
      (fun b w s' H' hp hw => ?_)
    subst hw
    exact specR_returnI _ (boolW b) (by simp +decide [sev, Env.get]) (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · have hb : (ci.name == be || ci.name == bl) = false := by
      cases e : (ci.name == be || ci.name == bl) <;> simp_all [boolW]
    rw [ite_eq_right (by simp [hb])]
    refine specR_pinAtI hok PIN_NAT (by decide) npA (by decide) ?_
    refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
      (pin_emptyLevels_cell hok) npG (by decide) ?_
    refine ILP.callE_spec npR fInternConst [lEn, lEus] [vv npA, vv npG] constBody
      [_, Enc.idxW C.pins.emptyLevels] (by decide) rfl (by decide) hc.ic
      ⟨by first | (simp <;> rfl) | rfl, by first | (simp <;> rfl) | rfl, trivial⟩
      (by exact const_body_spec ra C hok s _ _) (fun nc s1 => ?_)
    exact specR_returnI _ (boolW (e == nc)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
      (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

def ntyLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, npA, npG, npR, npD, npE, npF, npW]

/-- `natOpTyPinned`: the stored type `Nat → Nat` (`pred`) or `Nat → Nat → cod`. -/
def ntyBody (C : Ctx) : ProgHOL 64 := prologue ntyLocals
  (ldPin C npA PIN_NAT
  (.seq (.assign .local npG (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (.seq (.call (some (some (.local, npR), none)) fInternConst [vv npA, vv npG])
  (ldPin C npD PIN_NAT_PRED
  (.ite (.cmp .equal (vv npN) (vv npD))
    (.ite (tagIsE npX 6)
      (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv npX)) (.seq eViewP
      (.seq (.assign .local npE (.load .one (vv lRp)))
      (.seq (.assign .local npF (.load .one (.op .add [vv lRp, .const 8])))
      (.ite (.cmp .notEqual (vv npE) (vv npR)) (.return (.const 0))
      (.seq (.call (some (some (.local, npW), none)) fNcod [vv npN, vv npF]) (.return (vv npW)))))))))
      (.return (.const 0)))
    (.ite (tagIsE npX 6)
      (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv npX)) (.seq eViewP
      (.seq (.assign .local npE (.load .one (vv lRp)))
      (.seq (.assign .local npF (.load .one (.op .add [vv lRp, .const 8])))
      (.ite (tagIsE npF 6)
        (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv npF)) (.seq eViewP
        (.seq (.assign .local npD (.load .one (vv lRp)))
        (.seq (.assign .local npF (.load .one (.op .add [vv lRp, .const 8])))
        (.ite (.op .and [.cmp .equal (vv npE) (vv npR), .cmp .equal (vv npD) (vv npR)])
          (.seq (.call (some (some (.local, npW), none)) fNcod [vv npN, vv npF]) (.return (vv npW)))
          (.return (.const 0))))))))
        (.return (.const 0))))))))
      (.return (.const 0))))))))

theorem nty_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ntyLocals → (ctxEnv C ++ [npN, npX].zip vals).get x = none :=
  Knot.params_none C ntyLocals [npN, npX] vals (by decide) (by decide)

section
variable {σ : Type}

theorem specR_ncodI {C : Ctx} (ra : ConPanqueque.Hash.RuntimeAssumptions) (hok : CtxOK C) (hc : NlCodes C)
    {s : AState} {Γ : Env} {M : Mem} (ci : IConstantInfo) (e : EIdx)
    (gN : Γ.get npN = some (Enc.idxW ci.name)) (gF : Γ.get npF = some (Enc.idxW e)) :
    SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ ntyLocals))
      (.seq (.call (some (some (.local, npW), none)) fNcod [vv npN, vv npF]) (.return (vv npW))) s
      (natOpCod (C.fe.push ci) ci.name e) (PostB C) := by
  refine specR_congr (m' := natOpCod (C.fe.push ci) ci.name e >>= fun b => pure b) (by simp only [bind_pure]) ?_
  refine specR_callNIH (C := C) npW fNcod [npN, npX] [vv npN, vv npF] (ncodBody C)
    [Enc.idxW ci.name, Enc.idxW e] (by decide) rfl (by decide) hc.ncod ⟨by simp [sev, gN], by simp [sev, gF], trivial⟩
    (PostB C) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [npN, npX] _ rfl hlk) (ncod_spec ra C hok hc s ci e))
    (fun b w s' H' hp hw => ?_)
  subst hw
  exact specR_returnI _ (boolW b) (by simp +decide [sev, Env.get]) (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`natOpTyPinned`** at the environment with the definition `ci` pushed. -/
theorem nty_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NlCodes C) (s : AState)
    (ci : IConstantInfo) (ty : EIdx) :
    SpecR (σ := σ) (Pre C s [(npN, Enc.idxW ci.name), (npX, Enc.idxW ty)]) (ntyBody C) s
      (natOpTyPinned (C.fe.push ci) ci.name ty) (PostB C) := by
  refine specR_prologue (postB_locals C) (nty_none C [Enc.idxW ci.name, Enc.idxW ty]) ?_
  unfold natOpTyPinned
  simp only [natPredName, pinNatPred, constE, emptyLevels, pinNat, bind_assoc]
  unfold ldPin
  refine specR_pinAtI hok PIN_NAT (by decide) npA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) npG (by decide) ?_
  refine ILP.callE_spec npR fInternConst [lEn, lEus] [vv npA, vv npG] constBody
    [_, Enc.idxW C.pins.emptyLevels] (by decide) rfl (by decide) hc.ic
    ⟨by first | (simp <;> rfl) | rfl, by first | (simp <;> rfl) | rfl, trivial⟩
    (by exact const_body_spec ra C hok s _ _) (fun nc s1 => ?_)
  refine specR_pinAtI hok PIN_NAT_PRED (by decide) npD (by decide) ?_
  generalize C.pins.names[PIN_NAT_PRED]'(by rw [hok.pinsRel.1]; decide) = pr
  have hret : ∀ (Γ' : Env) (M' : Mem), SpecR (σ := σ) (Inv C s1 Γ' M' (ctxLocals ++ ntyLocals)) (.return (.const 0)) s1
      (pure false) (PostB C) :=
    fun Γ' M' => specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ (boolW (ci.name == pr)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine Knot.specR_tagIteV npX ty 6 (by decide) (by decide) (by simp +decide [Env.get, ctxEnv])
      (fun htg => ?_) (fun htg => ?_)
    · rw [ite_eq_left (show (ty.tag == ETag.forallE) = true by simp [htg, ETag.forallE])]
      refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
      refine specR_assignI lDh (vv npX) (Enc.idxW ty) (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
      refine specR_viewP (C := C) ty (by simp) (by simp +decide [Env.get] <;> rfl)
        (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn _ => ?_)
      refine specR_congr (view_bind_eq ty vw _ s1 hv) ?_
      have h6 : vw.tagN = 6 := by rw [htn, htg]; rfl
      obtain ⟨d, b, rfl⟩ : ∃ d b, vw = .forallE d b := by cases vw <;> simp [ENodeView.tagN] at h6 ⊢
      refine specR_loadI' npE (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW d) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW d) [Enc.idxW b] []) ?_
      refine specR_loadI' npF _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW d) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ (boolW (!(d == nc))) (by simp +decide [sev, Env.get]; exact neIdx_w _ _)
        (fun h => ?_) (fun h => ?_)
      · have he : (d == nc) = false := by cases h' : (d == nc) <;> simp_all [boolW]
        simp only [he, Bool.false_eq_true, ite_false]
        exact hret _ _
      · have he : (d == nc) = true := by cases h' : (d == nc) <;> simp_all [boolW]
        simp only [he, ite_true]
        exact specR_ncodI ra hok hc ci b (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get])
    · rw [ite_eq_right (show ¬ (ty.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg)]
      exact hret _ _
  · rw [ite_eq_right (by simp [eqb_w' _ _ h])]
    refine Knot.specR_tagIteV npX ty 6 (by decide) (by decide) (by simp +decide [Env.get, ctxEnv])
      (fun htg => ?_) (fun htg => ?_)
    · rw [ite_eq_left (show (ty.tag == ETag.forallE) = true by simp [htg, ETag.forallE])]
      refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
      refine specR_assignI lDh (vv npX) (Enc.idxW ty) (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
      refine specR_viewP (C := C) ty (by simp) (by simp +decide [Env.get] <;> rfl)
        (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn _ => ?_)
      refine specR_congr (view_bind_eq ty vw _ s1 hv) ?_
      have h6 : vw.tagN = 6 := by rw [htn, htg]; rfl
      obtain ⟨d, r, rfl⟩ : ∃ d b, vw = .forallE d b := by cases vw <;> simp [ENodeView.tagN] at h6 ⊢
      refine specR_loadI' npE (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW d) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW d) [Enc.idxW r] []) ?_
      refine specR_loadI' npF _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW r) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW d) (Enc.idxW r) [] []) ?_
      dsimp only
      refine Knot.specR_tagIteV npF r 6 (by decide) (by decide) (by simp +decide [Env.get])
        (fun htg2 => ?_) (fun htg2 => ?_)
      · rw [ite_eq_left (show (r.tag == ETag.forallE) = true by simp [htg2, ETag.forallE])]
        refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
        refine specR_assignI lDh (vv npF) (Enc.idxW r) (by decide) (by simp +decide [Env.get]) ?_
        refine specR_viewP (C := C) r (by simp) (by simp +decide [Env.get] <;> rfl)
          (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw2 P2 hv2 htn2 _ => ?_)
        refine specR_congr (view_bind_eq r vw2 _ s1 hv2) ?_
        have h62 : vw2.tagN = 6 := by rw [htn2, htg2]; rfl
        obtain ⟨d2, b, rfl⟩ : ∃ d b, vw2 = .forallE d b := by cases vw2 <;> simp [ENodeView.tagN] at h62 ⊢
        refine specR_loadI' npD (vv lRp) P2 (P2 + BitVec.ofNat 64 0) (Enc.idxW d2) (by decide) (by simp) (by simp)
          (List.mem_append_left _ (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P2 (Enc.idxW d2) [Enc.idxW b] [])) ?_
        refine specR_loadI' npF _ (P2 + 8) (P2 + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
          (List.mem_append_left _ (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P2 (Enc.idxW d2) (Enc.idxW b) [] [])) ?_
        dsimp only
        refine specR_ifI _ (boolW (d == nc && d2 == nc))
          (by simp +decide [sev, Env.get]; rw [eqIdx_w', eqIdx_w']; exact and_w _ _) (fun h => ?_) (fun h => ?_)
        · have he : (d == nc && d2 == nc) = true := by cases h' : (d == nc && d2 == nc) <;> simp_all [boolW]
          rw [ite_eq_left he]
          exact specR_ncodI ra hok hc ci b (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get])
        · have he : (d == nc && d2 == nc) = false := by cases h' : (d == nc && d2 == nc) <;> simp_all [boolW]
          rw [ite_eq_right (by simp [he])]
          exact hret _ _
      · rw [ite_eq_right (show ¬ (r.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg2)]
        exact hret _ _
    · rw [ite_eq_right (show ¬ (ty.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg)]
      exact hret _ _

end

/-! ## The gate's reads at the pushed environment (`checkStructuralNatPinAtFe2`) -/

def npC := ofString "np_c"
def fNg := ofString "natPinGuard"
def ngLocals : List MlS := [npN, npP, npL, npT, npR]

/-- The definition's constant value at `npC`: the guard, the operation's ground, the `Bool` constructors, the
stored type; any `false` stops. -/
def ngBody : ProgHOL 64 := prologue ngLocals
  (.seq (.assign .local npN (.load .one (vv npC)))
  (.seq (.assign .local npP (.load .one (.op .add [vv npC, .const 8])))
  (.seq (.assign .local npL (.load .one (vv npP)))
  (.seq (.assign .local npT (.load .one (.op .add [vv npC, .const 16])))
  (.seq (.call (some (some (.local, npR), none)) fNl [vv npN])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (.seq (.call (some (some (.local, npR), none)) fNd [vv npN])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (.seq (.call (some (some (.local, npR), none)) fNb [vv npN])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (.ite (.cmp .notEqual (vv npL) (.const 0)) hang
  (.seq (.call (some (some (.local, npR), none)) fNty [vv npN, vv npT])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang (.return (.const 0)))))))))))))))

/-- The code the gate's reads call. -/
structure NgCodes (C : Ctx) : Prop where
  nl : NlCodes C
  fnl : C.code.lookup fNl = some ([npN].map (fun p => (p, ShapeHOL.one)), nlBody C, .one)
  fnd : C.code.lookup fNd = some ([npN].map (fun p => (p, ShapeHOL.one)), ndBody C, .one)
  fnb : C.code.lookup fNb = some ([npN].map (fun p => (p, ShapeHOL.one)), nbBody C, .one)
  fnty : C.code.lookup fNty = some ([npN, npX].map (fun p => (p, ShapeHOL.one)), ntyBody C, .one)

section
variable {σ : Type}

theorem ng_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ngLocals → (ctxEnv C ++ [npC].zip vals).get x = none :=
  Knot.params_none C ngLocals [npC] vals (by decide) (by decide)

/-- After the gate's reads: the value, the heap grown. -/
def PostNG (C : Ctx) (v : EIdx) (a : EIdx) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  a = v ∧ ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st

theorem postNG_locals (C : Ctx) (v : EIdx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNG C v a w s' st → PostNG C v a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, H', hp, hsr⟩ => ⟨h1, H', hp, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem specR_boolCall {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM Bool} {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length) (hx : x ∈ D)
    (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hB : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s m (PostB C))
    (hk : ∀ b s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, boolW b) :: Γ) [] D) rest s' (k b) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (m >>= k) R :=
  specR_callNIH x f ps es B vs hnd hl hx hC hes (PostB C) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps _ hl hlk) hB)
    (fun b w s' H' hp hw => by subst hw; exact hk b s' H' hp)

/-- **The gate's reads** at the environment with the definition pushed. -/
theorem ng_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NgCodes C) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s [(npC, cellA C q)]) ngBody s
      (checkStructuralNatPinAtFe2 (C.fe.push (.defnInfo cv v hint)) cv.name) (PostNG C v) := by
  refine specR_prologue (postNG_locals C v) (ng_none C [cellA C q]) ?_
  set ci : IConstantInfo := .defnInfo cv v hint with hci
  have hcn : ci.name = cv.name := rfl
  unfold checkStructuralNatPinAtFe2
  rw [natOpGuard_eq]
  simp only [bind_assoc]
  refine UD.specR_heapLoadI' (C := C) npN _ q _ hn (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine UD.specR_heapLoadI' (C := C) npP _ (q + 1) _ hl (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C q) ?_
  refine UD.specR_heapLoadI' (C := C) npL _ o _ (by simpa using hb.1) (by decide) (by simp +decide [Env.get]) ?_
  refine UD.specR_heapLoadI' (C := C) npT _ (q + 2) _ ht (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add_ofNat C q 2) ?_
  rw [← hcn]
  refine specR_boolCall npR fNl [npN] [vv npN] (nlBody C) [Enc.idxW ci.name] (by decide) rfl (by decide) hc.fnl
    ⟨by simp +decide [Env.get], trivial⟩ (nl_spec ra C hok hc.nl s ci rfl) (fun b1 s1 H1 hp1 => ?_)
  refine specR_ifI _ (boolW (!b1)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h1 => ?_)
  have e1 : b1 = true := by cases b1 <;> simp_all [boolW]
  subst e1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok1 := ctxOK_H hok H1
  simp only [bind_assoc]
  rw [← bind_assoc]
  refine specR_boolCall npR fNd [npN] [vv npN] (ndBody (ctxH C H1)) [Enc.idxW ci.name] (by decide) rfl (by decide)
    hc.fnd ⟨by simp +decide [Env.get], trivial⟩ (nd_spec (ctxH C H1) hok1 (by ctx_tr hc.nl) s1 ci)
    (fun b2 s2 H2 hp2 => ?_)
  refine specR_ifI _ (boolW (!b2)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h2 => ?_)
  have e2 : b2 = true := by cases b2 <;> simp_all [boolW]
  subst e2
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok2 := ctxOK_H hok H2
  refine specR_boolCall npR fNb [npN] [vv npN] (nbBody (ctxH C H2)) [Enc.idxW ci.name] (by decide) rfl (by decide)
    hc.fnb ⟨by simp +decide [Env.get], trivial⟩ (nb_spec ra (ctxH C H2) hok2 (by ctx_tr hc.nl) s2 ci)
    (fun g s3 H3 hp3 => ?_)
  refine specR_ifI _ (boolW (!g)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h3 => ?_)
  have e3 : g = true := by cases g <;> simp_all [boolW]
  subst e3
  have hf : (C.fe.push (.defnInfo cv v hint)).find? (IConstantInfo.defnInfo cv v hint).name =
      some (.defnInfo cv v hint) := by rw [IFEnv.find?_push]; simp
  simp only [natOpStoredOk, hci, hf]
  refine specR_ifI _ (boolW (!cv.levelParams.isEmpty)) (by simp +decide [sev, Env.get]; exact notEmpty_w _ (by omega))
    (fun _ => specR_hangI) (fun h4 => ?_)
  have e4 : cv.levelParams.isEmpty = true := by cases e : cv.levelParams.isEmpty <;> simp_all [boolW]
  rw [ite_eq_left e4]
  have hok3 := ctxOK_H hok H3
  refine specR_boolCall npR fNty [npN, npX] [vv npN, vv npT] (ntyBody (ctxH C H3)) [Enc.idxW ci.name, Enc.idxW cv.type]
    (by decide) rfl (by decide) hc.fnty ⟨by simp +decide [Env.get]; rfl, by simp +decide [Env.get], trivial⟩
    (nty_spec ra (ctxH C H3) hok3 (by ctx_tr hc.nl) s3 ci cv.type) (fun d s4 H4 hp4 => ?_)
  refine specR_ifI _ (boolW (!d)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h5 => ?_)
  have e5 : d = true := by cases d <;> simp_all [boolW]
  subst e5
  simp only [Bool.and_self, ite_true, pure_bind]
  exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, H4, hp1.trans (hp2.trans (hp3.trans hp4)), sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `substConst0`: the operation replaced by its value through an application spine -/

def sbA := ofString "sb_a"
def sbB := ofString "sb_b"
def sbX := ofString "sb_x"
def sbY := ofString "sb_y"
def sbZ := ofString "sb_z"
def fSub := ofString "substConst0"
def sbParams : List MlS := [pFu, pH, npN, npR]
def sbLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, sbA, sbB, sbX, sbY, sbZ]

/-- The projection arm once its index is in `sbB`: the struct walked, the node interned. -/
def sbProjK : ProgHOL 64 :=
  .ite (.cmp .notLower (vv sbB) (.const (BitVec.ofNat 64 (2 ^ 63)))) hang
  (.seq (.assign .local sbA (.load .one (.op .add [vv lRp, .const 8])))
  (.seq (.call (some (some (.local, sbX), none)) fSub [.op .sub [vv pFu, .const 1], vv sbA, vv npN, vv npR])
  (.seq (.call (some (some (.local, sbZ), none)) fInternProj [vv sbY, vv sbX, vv sbB]) (.return (vv sbZ)))))

/-- The projection arm: two words before the index's limbs; an index of two limbs or more stops. -/
def sbProj : ProgHOL 64 :=
  .seq (.assign .local sbY (.load .one (vv lRp)))
  (.ite (.cmp .equal (vv lRn) (.const 2)) (.seq (.assign .local sbB (.const 0)) sbProjK)
  (.ite (.cmp .equal (vv lRn) (.const 3)) (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 16]))) sbProjK)
    hang))

def sbBody (C : Ctx) : ProgHOL 64 := prologue sbLocals
  (.ite (.cmp .equal (vv pFu) (.const 0)) hang
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 3))
    (.seq (.assign .local sbA (.load .one (vv lRp)))
    (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.assign .local sbX (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
    (.ite (.op .and [.cmp .equal (vv sbA) (vv npN), .cmp .equal (vv sbB) (vv sbX)]) (.return (vv npR))
      (.return (vv pH))))))
  (.ite (.cmp .equal (vv lDg) (.const 4))
    (.seq (.assign .local sbA (.load .one (vv lRp)))
    (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.call (some (some (.local, sbX), none)) fSub [.op .sub [vv pFu, .const 1], vv sbA, vv npN, vv npR])
    (.seq (.call (some (some (.local, sbY), none)) fSub [.op .sub [vv pFu, .const 1], vv sbB, vv npN, vv npR])
    (.seq (.call (some (some (.local, sbZ), none)) fInternApp [vv sbX, vv sbY]) (.return (vv sbZ)))))))
  (.ite (.cmp .equal (vv lDg) (.const 9)) sbProj (.return (vv pH)))))))))

structure SbCodes (C : Ctx) : Prop where
  self : C.code.lookup fSub = some (sbParams.map (fun p => (p, ShapeHOL.one)), sbBody C, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  pj : C.code.lookup fInternProj = some ([(lEp, .one), (lEe, .one), (lIw, .one)], projBody, .one)

section
variable {σ : Type}

theorem sb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sbLocals → (ctxEnv C ++ sbParams.zip vals).get x = none :=
  Knot.params_none C sbLocals sbParams vals (by decide) (by decide)

/-- **`substConst0`** at fuel `fu`. -/
theorem sb_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SbCodes C) (n : NIdx)
    (r : EIdx) : ∀ fu, fu < 2 ^ 64 → ∀ (s : AState) (h : EIdx),
      SpecR (σ := σ) (Pre C s (sbParams.zip [BitVec.ofNat 64 fu, Enc.idxW h, Enc.idxW n, Enc.idxW r])) (sbBody C) s
        (substConst0 n r fu h) (PostE C) := by
  intro fu
  induction fu with
  | zero =>
    intro _ s h
    refine specR_prologue (postE_locals C) (sb_none C _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sbParams, ctxEnv]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  | succ k ih =>
    intro hk s h
    refine specR_prologue (postE_locals C) (sb_none C _) ?_
    have hk0 : BitVec.ofNat 64 (k + 1) ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sbParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hk0)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [substConst0]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, sbParams, ctxEnv]) ?_
    refine specR_viewP (C := C) h (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn hlen => ?_)
    refine specR_congr (view_bind_eq h vw _ s hv) ?_
    have hret : ∀ (Γ : Env) (M : Mem), Γ.get pH = some (Enc.idxW h) →
        SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ sbLocals)) (.return (vv pH)) s (pure h) (PostE C) :=
      fun Γ M g => specR_returnI _ _ (by simp [sev, g]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    cases vw with
    | const c us =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW c) [Enc.idxW us] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW us) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encConst] using wordsAt_mem1 P (Enc.idxW c) (Enc.idxW us) [] []) ?_
      simp only [emptyLevels]
      refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
        (pin_emptyLevels_cell hok) sbX (by decide) ?_
      refine specR_ifI _ (boolW (c == n && us == C.pins.emptyLevels))
        (by simp +decide [sev, Env.get, sbParams, ctxEnv]; rw [eqIdx_w', eqIdx_w']; exact and_w _ _) (fun hw => ?_) (fun hw => ?_)
      · have e : (c == n && us == C.pins.emptyLevels) = true := by
          cases e : (c == n && us == C.pins.emptyLevels) <;> simp_all [boolW]
        rw [ite_eq_left e]
        exact specR_returnI _ _ (by simp +decide [sev, Env.get, sbParams, ctxEnv])
          (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have e : (c == n && us == C.pins.emptyLevels) = false := by
          cases e : (c == n && us == C.pins.emptyLevels) <;> simp_all [boolW]
        rw [ite_eq_right (by simp [e])]
        exact hret _ _ (by simp +decide [Env.get, sbParams, ctxEnv])
    | app f a =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW f) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P (Enc.idxW f) [Enc.idxW a] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW a) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encApp] using wordsAt_mem1 P (Enc.idxW f) (Enc.idxW a) [] []) ?_
      refine specR_dropM ?_
      simp only [bind_assoc]
      refine ILP.callE_spec sbX fSub sbParams [.op .sub [vv pFu, .const 1], vv sbA, vv npN, vv npR] (sbBody C)
        [BitVec.ofNat 64 k, Enc.idxW f, Enc.idxW n, Enc.idxW r] (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get, sbParams, ctxEnv]; exact Ex.ofNat_succ_sub_one k,
          by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, sbParams, ctxEnv],
          by simp +decide [sev, Env.get, sbParams, ctxEnv], trivial⟩
        (ih (by omega) s f) (fun f' s1 => ?_)
      refine ILP.callE_spec sbY fSub sbParams [.op .sub [vv pFu, .const 1], vv sbB, vv npN, vv npR] (sbBody C)
        [BitVec.ofNat 64 k, Enc.idxW a, Enc.idxW n, Enc.idxW r] (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get, sbParams, ctxEnv]; exact Ex.ofNat_succ_sub_one k,
          by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, sbParams, ctxEnv],
          by simp +decide [sev, Env.get, sbParams, ctxEnv], trivial⟩
        (ih (by omega) s1 a) (fun a' s2 => ?_)
      refine specR_congr (m' := internAppE f' a' >>= fun z => pure z) (by first | rfl | (simp only [bind_pure]; rfl) | (simp only [bind_pure]) | simp) ?_
      refine specR_internAppI ra hok hc.app sbZ (vv sbX) (vv sbY) f' a' (by decide) (by simp +decide [sev, Env.get])
        (by simp +decide [sev, Env.get]) (fun z s3 => ?_)
      exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | proj nm i e =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have hlenp : (encEView (.proj nm i e)).length = 2 + (Enc.limbs i).length := by simp [encEView, Enc.encProj]; omega
      unfold sbProj
      refine specR_loadI' sbY (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW nm) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encProj] using wordsAt_mem0 P (Enc.idxW nm) (Enc.idxW e :: Enc.limbs i) []) ?_
      -- the index in `sbB`: the struct, then the node
      have hK : ∀ (Γ : Env), i < 2 ^ 63 → Γ.get lRp = some P → Γ.get sbB = some (BitVec.ofNat 64 i) →
          Γ.get sbY = some (Enc.idxW nm) → Γ.get pFu = some (BitVec.ofNat 64 (k + 1)) → Γ.get npN = some (Enc.idxW n) →
          Γ.get npR = some (Enc.idxW r) →
          SpecR (σ := σ) (Inv C s Γ (wordsAt P (encEView (.proj nm i e)) ++ []) (ctxLocals ++ sbLocals)) sbProjK s
            (substConst0 n r k e >>= fun x => internE (.proj nm i x)) (PostE C) := by
        intro Γ i63 gP gB gY gF gN gR
        unfold sbProjK
        have hlt : ¬ (2 ^ 63 ≤ i) := by omega
        refine specR_ifI _ 0 (by simp only [sev, sev_vv, gB]; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> omega)
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_loadI' sbA _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW e) (by decide) (by simp [sev, gP]) rfl
          (by simpa [encEView, Enc.encProj] using wordsAt_mem1 P (Enc.idxW nm) (Enc.idxW e) (Enc.limbs i) []) ?_
        refine specR_dropM ?_
        refine ILP.callE_spec sbX fSub sbParams [.op .sub [vv pFu, .const 1], vv sbA, vv npN, vv npR] (sbBody C)
          [BitVec.ofNat 64 k, Enc.idxW e, Enc.idxW n, Enc.idxW r] (by decide) rfl (by decide) hc.self
          ⟨by simp +decide [sev, Env.get_cons, gF]; exact Ex.ofNat_succ_sub_one k,
            by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, gN],
            by simp +decide [sev, Env.get_cons, gR], trivial⟩
          (ih (by omega) s e) (fun e' s1 => ?_)
        refine specR_congr (m' := internProjE nm i e' >>= fun z => pure z) (by first | rfl | (simp only [bind_pure]; rfl)) ?_
        refine specR_internProjI ra hok hc.pj sbZ (vv sbY) (vv sbX) (vv sbB) nm i e' i63 (by decide)
          (by simp +decide [sev, Env.get_cons, gY]) (by simp +decide [sev, Env.get_cons])
          (by simp +decide [sev, Env.get_cons, gB]) (fun z s3 => ?_)
        exact specR_returnI _ _ (by simp +decide [sev, Env.get_cons]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      by_cases i0 : i = 0
      · subst i0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlenp, Enc.limbs, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_assignI sbB (.const 0) 0 (by decide) rfl ?_
        exact hK _ (by decide) (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])
          (by simp +decide [Env.get_cons]) (by simp +decide [Env.get, sbParams, ctxEnv])
          (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get, sbParams, ctxEnv])
      by_cases ib : i < 2 ^ 64
      · have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlenp, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_loadI' sbB _ (P + 16) (P + BitVec.ofNat 64 16) (BitVec.ofNat 64 i) (by decide)
          (by simp +decide [sev, Env.get_cons]) rfl
          (by simpa [encEView, Enc.encProj, hl] using wordsAt_mem2 P (Enc.idxW nm) (Enc.idxW e) (BitVec.ofNat 64 i) [] []) ?_
        by_cases h63 : i < 2 ^ 63
        · exact hK _ h63 (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])
            (by simp +decide [Env.get_cons]) (by simp +decide [Env.get, sbParams, ctxEnv])
            (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get, sbParams, ctxEnv])
        · unfold sbProjK
          exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
      have hge : 2 ≤ (Enc.limbs i).length := by
        have := (Big.limbs_length_lt_iff i 1).not.mpr (by simp [Big.B]; omega); omega
      have hsh' : 2 + (Enc.limbs i).length < 2 ^ 61 := by rw [← hlenp]; exact hlen
      have hn2 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 2#64 := by
        intro e'; have := congrArg BitVec.toNat e'; simp at this; omega
      have hn3 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 3#64 := by
        intro e'; have := congrArg BitVec.toNat e'; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn2)
        (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn3)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    | _ =>
      all_goals
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        exact hret _ _ (by simp +decide [Env.get, sbParams, ctxEnv])

end

/-! ## `natAp1`, `natAp2` -/

def apN := ofString "ap_n"
def apA := ofString "ap_a"
def apB := ofString "ap_b"
def apE := ofString "ap_e"
def apF := ofString "ap_f"
def apR := ofString "ap_r"
def fAp1 := ofString "natAp1"
def fAp2 := ofString "natAp2"
def ap1Params : List MlS := [apN, apA]
def ap2Params : List MlS := [apN, apA, apB]
def apLocals : List MlS := [apE, apF, apR]

def ap1Body (C : Ctx) : ProgHOL 64 := prologue apLocals
  (.seq (.assign .local apE (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (.seq (.call (some (some (.local, apF), none)) fInternConst [vv apN, vv apE])
  (.seq (.call (some (some (.local, apR), none)) fInternApp [vv apF, vv apA]) (.return (vv apR)))))

def ap2Body : ProgHOL 64 := prologue apLocals
  (.seq (.call (some (some (.local, apF), none)) fAp1 [vv apN, vv apA])
  (.seq (.call (some (some (.local, apR), none)) fInternApp [vv apF, vv apB]) (.return (vv apR))))

structure ApCodes (C : Ctx) : Prop where
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  ap1 : C.code.lookup fAp1 = some (ap1Params.map (fun p => (p, ShapeHOL.one)), ap1Body C, .one)
  ap2 : C.code.lookup fAp2 = some (ap2Params.map (fun p => (p, ShapeHOL.one)), ap2Body, .one)

section
variable {σ : Type}

theorem ap1_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ApCodes C) (s : AState)
    (n : NIdx) (a : EIdx) :
    SpecR (σ := σ) (Pre C s (ap1Params.zip [Enc.idxW n, Enc.idxW a])) (ap1Body C) s (natAp1 n a) (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C apLocals ap1Params _ (by decide) (by decide)) ?_
  simp only [natAp1, constE, emptyLevels, bind_assoc]
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) apE (by decide) ?_
  refine ILP.callE_spec apF fInternConst [lEn, lEus] [vv apN, vv apE] constBody
    [Enc.idxW n, Enc.idxW C.pins.emptyLevels] (by decide) rfl (by decide) hc.ic
    ⟨by simp +decide [sev, Env.get, ap1Params, ctxEnv], by simp +decide [sev, Env.get], trivial⟩
    (by exact const_body_spec ra C hok s _ _) (fun f s1 => ?_)
  refine specR_congr (m' := internAppE f a >>= fun z => pure z) (by simp only [bind_pure]; rfl) ?_
  refine specR_internAppI ra hok hc.app apR (vv apF) (vv apA) f a (by decide) (by simp +decide [sev, Env.get])
    (by simp +decide [sev, Env.get, ap1Params, ctxEnv]) (fun z s2 => ?_)
  exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem ap2_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ApCodes C) (s : AState)
    (n : NIdx) (a b : EIdx) :
    SpecR (σ := σ) (Pre C s (ap2Params.zip [Enc.idxW n, Enc.idxW a, Enc.idxW b])) ap2Body s (natAp2 n a b)
      (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C apLocals ap2Params _ (by decide) (by decide)) ?_
  simp only [natAp2]
  refine ILP.callE_spec apF fAp1 ap1Params [vv apN, vv apA] (ap1Body C) [Enc.idxW n, Enc.idxW a] (by decide) rfl
    (by decide) hc.ap1 ⟨by simp +decide [sev, Env.get, ap2Params, ctxEnv], by simp +decide [sev, Env.get, ap2Params, ctxEnv], trivial⟩
    (ap1_spec ra C hok hc s n a) (fun f s1 => ?_)
  refine specR_congr (m' := internAppE f b >>= fun z => pure z) (by simp only [bind_pure]; rfl) ?_
  refine specR_internAppI ra hok hc.app apR (vv apF) (vv apB) f b (by decide) (by simp +decide [sev, Env.get])
    (by simp +decide [sev, Env.get, ap2Params, ctxEnv]) (fun z s2 => ?_)
  exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- `x := natAp1(e1, e2); rest`. -/
theorem specR_ap1I {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : ApCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (e1 e2 : ExpHOL 64) (n : NIdx) (a : EIdx) (hx : x ∈ D)
    (he1 : sev Γ e1 = some (Enc.idxW n)) (he2 : sev Γ e2 = some (Enc.idxW a))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fAp1 [e1, e2]) rest) s (natAp1 n a >>= k) R :=
  ILP.callE_spec x fAp1 ap1Params [e1, e2] (ap1Body C) [Enc.idxW n, Enc.idxW a] (by decide) rfl hx hc.ap1
    ⟨he1, he2, trivial⟩ (ap1_spec ra C hok hc s n a) hk

/-- `x := natAp2(e1, e2, e3); rest`. -/
theorem specR_ap2I {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : ApCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (e1 e2 e3 : ExpHOL 64) (n : NIdx) (a b : EIdx)
    (hx : x ∈ D) (he1 : sev Γ e1 = some (Enc.idxW n)) (he2 : sev Γ e2 = some (Enc.idxW a))
    (he3 : sev Γ e3 = some (Enc.idxW b))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fAp2 [e1, e2, e3]) rest) s
      (natAp2 n a b >>= k) R :=
  ILP.callE_spec x fAp2 ap2Params [e1, e2, e3] ap2Body [Enc.idxW n, Enc.idxW a, Enc.idxW b] (by decide) rfl hx hc.ap2
    ⟨he1, he2, he3, trivial⟩ (ap2_spec ra C hok hc s n a b) hk

end

/-! ## Equation lists -/

def eqW := ofString "eq_w"
def eqV := ofString "eq_v"

/-- Cons the pairs in the given variables onto the list in `eqW`, last pair first; return the list. -/
def mkR (C : Ctx) : List (MlS × MlS) → ProgHOL 64
  | [] => .return (vv eqW)
  | (a, b) :: rest => alloc3 C eqV (vv a) (vv b) (vv eqW) (.seq (.assign .local eqW (vv eqV)) (mkR C rest))

section
variable {σ : Type}

theorem mkR_spec (C0 : Ctx) (hok0 : CtxOK C0) (D : List MlS) (hW : eqW ∈ D) (hV : eqV ∈ D) :
    ∀ (L : List (MlS × MlS)) (Vs : List (EIdx × EIdx)), L.length = Vs.length →
    ∀ (Acc : List (EIdx × EIdx)) (H : List (BitVec 64)) (wt : BitVec 64) (Γ : Env) (s : AState), C0.H <+: H →
      PairList C0.HB H wt Acc → Γ.get eqW = some wt →
      (∀ i (hi : i < L.length) (hv : i < Vs.length), Γ.get L[i].1 = some (Enc.idxW Vs[i].1) ∧
        Γ.get L[i].2 = some (Enc.idxW Vs[i].2)) →
      (∀ p ∈ L, p.1 ≠ eqW ∧ p.1 ≠ eqV ∧ p.2 ≠ eqW ∧ p.2 ≠ eqV) →
      SpecR (σ := σ) (Inv (ctxH C0 H) s Γ [] D) (mkR C0 L) s (pure (Vs.reverse ++ Acc)) (PostPL C0)
  | [], [], _, Acc, H, wt, Γ, s, hp, hl, gW, _, _ => by
    exact specR_returnI _ wt (by simp [sev, gW]) (fun t ht => ⟨H, hp, by simpa using hl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (a, b) :: L, (A, B) :: Vs, hlen, Acc, H, wt, Γ, s, hp, hl, gW, gL, hd => by
    have ga := (gL 0 (by simp) (by simp)).1
    have gb := (gL 0 (by simp) (by simp)).2
    obtain ⟨da1, da2, db1, db2⟩ := hd (a, b) (by simp)
    unfold mkR
    refine specR_alloc3I (ctxOK_H hok0 H) eqV (vv a) (vv b) (vv eqW) (Enc.idxW A) (Enc.idxW B) wt hV
      (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by simpa using da2)]; simpa using ga)
      (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by simpa using db2)]; simpa using gb)
      (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by decide)]; exact gW) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1, g2⟩ := img3_get H2 ws (Enc.idxW A) (Enc.idxW B) wt hws
    have h3 := img3_prefix H2 ws (Enc.idxW A) (Enc.idxW B) wt hws
    have hp23 : H <+: _ := (hp2 : H <+: H2).trans h3
    refine specR_assignI eqW (vv eqV) (cellA C0 H2.length) hW (by simp [sev, Env.get_cons]; rfl) ?_
    have e : Vs.reverse ++ (A, B) :: Acc = ((A, B) :: Vs).reverse ++ Acc := by simp
    rw [← e]
    refine mkR_spec C0 hok0 D hW hV L Vs (by simpa using hlen) ((A, B) :: Acc) _ (cellA C0 H2.length) _ s
      (hp.trans hp23) ⟨H2.length, wt, rfl, g0, g1, g2, pairList_mono hp23 Acc wt hl⟩ (by simp [Env.get_cons])
      (fun i hi hv => ?_) (fun p hp' => hd p (List.mem_cons_of_mem _ hp'))
    have := gL (i + 1) (by simp; omega) (by simp; omega)
    obtain ⟨d1, d2, d3, d4⟩ := hd L[i] (List.mem_cons_of_mem _ (List.getElem_mem hi))
    simp only [List.getElem_cons_succ] at this
    simp [Env.get_cons, d1, d2, d3, d4, this]

end

/-! ## `natOpEquations 0` -/

def eqA := ofString "eq_a"
def eqE := ofString "eq_e"
def eqT := ofString "eq_t"
def eqX := ofString "eq_x"
def eqY := ofString "eq_y"
def eqZ := ofString "eq_z"
def eqSN := ofString "eq_sn"
def eqSX := ofString "eq_sx"
def eqSY := ofString "eq_sy"
def eqBT := ofString "eq_bt"
def eqBF := ofString "eq_bf"
def eqP := ofString "eq_p"
def eqL1 := ofString "eq_l1"
def eqL2 := ofString "eq_l2"
def eqL3 := ofString "eq_l3"
def eqL4 := ofString "eq_l4"
def eqR1 := ofString "eq_r1"
def eqR2 := ofString "eq_r2"
def fEqs := ofString "natOpEquations"
def eqsLocals : List MlS := [eqA, eqE, eqT, eqX, eqY, eqZ, eqSN, eqSX, eqSY, eqBT, eqBF, eqP, eqL1, eqL2, eqL3, eqL4,
  eqR1, eqR2, eqW, eqV]

def ldE (C : Ctx) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local eqE (.load .one (.const (ecell C (C.PO + pinCount + 0))))) k

/-- The recurrence equations of the operation `npN`, over the free variables `0`, `1`, as a pair list. -/
def eqsBody (C : Ctx) : ProgHOL 64 := prologue eqsLocals
  (ldPin C eqA PIN_NAT (ldE C (callX eqT fInternConst [vv eqA, vv eqE]
  (callX eqX fInternFVar [vv eqT, .const 0] (callX eqY fInternFVar [vv eqT, .const 1]
  (ldPin C eqA PIN_NAT_ZERO (ldE C (callX eqZ fInternConst [vv eqA, vv eqE]
  (ldPin C eqSN PIN_NAT_SUCC (callX eqSX fAp1 [vv eqSN, vv eqX] (callX eqSY fAp1 [vv eqSN, vv eqY]
  (ldPin C eqA PIN_BOOL_TRUE (ldE C (callX eqBT fInternConst [vv eqA, vv eqE]
  (ldPin C eqA PIN_BOOL_FALSE (ldE C (callX eqBF fInternConst [vv eqA, vv eqE]
  (.seq (.assign .local eqW (.const 0))
  (ldPin C eqP PIN_NAT_PRED (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp1 [vv npN, vv eqZ] (callX eqL2 fAp1 [vv npN, vv eqSX]
      (mkR C [(eqL2, eqX), (eqL1, eqZ)])))
  (ldPin C eqP PIN_NAT_ADD (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp2 [vv npN, vv eqX, vv eqZ] (callX eqL2 fAp2 [vv npN, vv eqX, vv eqSY]
      (callX eqR1 fAp2 [vv npN, vv eqX, vv eqY] (callX eqR2 fAp1 [vv eqSN, vv eqR1]
      (mkR C [(eqL2, eqR2), (eqL1, eqX)])))))
  (ldPin C eqP PIN_NAT_SUB (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp2 [vv npN, vv eqX, vv eqZ] (callX eqL2 fAp2 [vv npN, vv eqX, vv eqSY]
      (callX eqR1 fAp2 [vv npN, vv eqX, vv eqY] (ldPin C eqA PIN_NAT_PRED (callX eqR2 fAp1 [vv eqA, vv eqR1]
      (mkR C [(eqL2, eqR2), (eqL1, eqX)]))))))
  (ldPin C eqP PIN_NAT_MUL (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp2 [vv npN, vv eqX, vv eqZ] (callX eqL2 fAp2 [vv npN, vv eqX, vv eqSY]
      (callX eqR1 fAp2 [vv npN, vv eqX, vv eqY] (ldPin C eqA PIN_NAT_ADD (callX eqR2 fAp2 [vv eqA, vv eqR1, vv eqX]
      (mkR C [(eqL2, eqR2), (eqL1, eqZ)]))))))
  (ldPin C eqP PIN_NAT_POW (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp2 [vv npN, vv eqX, vv eqZ] (callX eqL3 fAp1 [vv eqSN, vv eqZ]
      (callX eqL2 fAp2 [vv npN, vv eqX, vv eqSY]
      (callX eqR1 fAp2 [vv npN, vv eqX, vv eqY] (ldPin C eqA PIN_NAT_MUL (callX eqR2 fAp2 [vv eqA, vv eqR1, vv eqX]
      (mkR C [(eqL2, eqR2), (eqL1, eqL3)])))))))
  (ldPin C eqP PIN_NAT_BEQ (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp2 [vv npN, vv eqZ, vv eqZ] (callX eqL2 fAp2 [vv npN, vv eqZ, vv eqSY]
      (callX eqL3 fAp2 [vv npN, vv eqSX, vv eqZ] (callX eqL4 fAp2 [vv npN, vv eqSX, vv eqSY]
      (callX eqR1 fAp2 [vv npN, vv eqX, vv eqY]
      (mkR C [(eqL4, eqR1), (eqL3, eqBF), (eqL2, eqBF), (eqL1, eqBT)]))))))
  (ldPin C eqP PIN_NAT_BLE (.ite (.cmp .equal (vv npN) (vv eqP))
    (callX eqL1 fAp2 [vv npN, vv eqZ, vv eqY] (callX eqL2 fAp2 [vv npN, vv eqSX, vv eqZ]
      (callX eqL3 fAp2 [vv npN, vv eqSX, vv eqSY] (callX eqR1 fAp2 [vv npN, vv eqX, vv eqY]
      (mkR C [(eqL3, eqR1), (eqL2, eqBF), (eqL1, eqBT)])))))
    (.return (.const 0))))))))))))))))))))))))))))))))))

structure EqsCodes (C : Ctx) : Prop where
  ap : ApCodes C
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)

section
variable {σ : Type}

theorem specR_pinAtI' {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : NIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (i : Nat) (hi : i < pinCount) (x : MlS) (hx : x ∈ D)
    (hk : SpecR (Inv C s ((x, Enc.idxW C.pins.names[i]!) :: Γ) M D) rest s (k C.pins.names[i]!) R) :
    SpecR (Inv C s Γ M D) (ldPin C x i rest) s (pinAt i >>= k) R := by
  refine specR_atEntry fun t ht => ?_
  exact specR_runBind (pinAt_run hok ht.sr.pins i hi) (specR_envLoadI x _ (C.PO + i) _ hx rfl (pin_cell hok i hi) hk)

theorem specR_pinRun {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {P : PState σ → Prop} {c : ProgHOL 64}
    {k : NIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hP : ∀ t, P t → SR C s t)
    (i : Nat) (hi : i < pinCount) (hk : SpecR P c s (k C.pins.names[i]!) R) : SpecR P c s (pinAt i >>= k) R := by
  refine specR_atEntry fun t ht => ?_
  exact specR_runBind (pinAt_run hok (hP t ht).pins i hi) hk

theorem specR_ldEI {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : LsIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hx : eqE ∈ D)
    (hk : SpecR (Inv C s ((eqE, Enc.idxW C.pins.emptyLevels) :: Γ) M D) rest s (k C.pins.emptyLevels) R) :
    SpecR (Inv C s Γ M D) (ldE C rest) s (emptyLevels >>= k) R :=
  specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) eqE hx hk

theorem eqs_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ eqsLocals → (ctxEnv C ++ [npN].zip vals).get x = none :=
  Knot.params_none C eqsLocals [npN] vals (by decide) (by decide)

/-- **`natOpEquations 0`**. -/
theorem eqs_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : EqsCodes C) (s : AState)
    (c : NIdx) :
    SpecR (σ := σ) (Pre C s [(npN, Enc.idxW c)]) (eqsBody C) s (natOpEquations 0 c) (PostPL C) := by
  refine specR_prologue (postPL_locals C) (eqs_none C [Enc.idxW c]) ?_
  unfold natOpEquations
  simp only [pinNat, pinNatZero, pinNatSucc, boolTrueName, boolFalseName, pinBoolTrue, pinBoolFalse, constE,
    natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName,
    natGcdName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName, pinNatPred, pinNatAdd,
    pinNatSub, pinNatMul, pinNatPow, pinNatBeq, pinNatBle, pinNatDiv, pinNatMod, pinNatGcd, pinNatLand, pinNatLor,
    pinNatXor, pinNatShiftLeft, pinNatShiftRight, bind_assoc]
  refine specR_pinAtI' hok PIN_NAT (by decide) eqA (by decide) ?_
  refine specR_ldEI hok (by decide) ?_
  refine ILP.callE_spec eqT fInternConst [lEn, lEus] [vv eqA, vv eqE] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨(by simp +decide [sev, Env.get, ctxEnv]; try rfl), (by simp +decide [sev, Env.get, ctxEnv]), trivial⟩ (by exact const_body_spec ra C hok _ _ _) (fun nt _ => ?_)
  refine ILP.specR_internFVarI ra hok hc.fv eqX (vv eqT) (.const 0) _ 0 (by decide) (by decide) (by simp +decide [sev, Env.get, ctxEnv]) rfl (fun x _ => ?_)
  refine ILP.specR_internFVarI ra hok hc.fv eqY (vv eqT) (.const 1) _ 1 (by decide) (by decide) (by simp +decide [sev, Env.get, ctxEnv]) rfl (fun y _ => ?_)
  refine specR_pinAtI' hok PIN_NAT_ZERO (by decide) eqA (by decide) ?_
  refine specR_ldEI hok (by decide) ?_
  refine ILP.callE_spec eqZ fInternConst [lEn, lEus] [vv eqA, vv eqE] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨(by simp +decide [sev, Env.get, ctxEnv]; try rfl), (by simp +decide [sev, Env.get, ctxEnv]), trivial⟩ (by exact const_body_spec ra C hok _ _ _) (fun z _ => ?_)
  refine specR_pinAtI' hok PIN_NAT_SUCC (by decide) eqSN (by decide) ?_
  refine specR_ap1I ra hok hc.ap eqSX (vv eqSN) (vv eqX) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun sx _ => ?_)
  refine specR_ap1I ra hok hc.ap eqSY (vv eqSN) (vv eqY) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun sy _ => ?_)
  refine specR_pinAtI' hok PIN_BOOL_TRUE (by decide) eqA (by decide) ?_
  refine specR_ldEI hok (by decide) ?_
  refine ILP.callE_spec eqBT fInternConst [lEn, lEus] [vv eqA, vv eqE] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨(by simp +decide [sev, Env.get, ctxEnv]; try rfl), (by simp +decide [sev, Env.get, ctxEnv]), trivial⟩ (by exact const_body_spec ra C hok _ _ _) (fun bT _ => ?_)
  refine specR_pinAtI' hok PIN_BOOL_FALSE (by decide) eqA (by decide) ?_
  refine specR_ldEI hok (by decide) ?_
  refine ILP.callE_spec eqBF fInternConst [lEn, lEus] [vv eqA, vv eqE] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨(by simp +decide [sev, Env.get, ctxEnv]; try rfl), (by simp +decide [sev, Env.get, ctxEnv]), trivial⟩ (by exact const_body_spec ra C hok _ _ _) (fun bF _ => ?_)
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_PRED (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_ADD (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_SUB (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_MUL (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_POW (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_BEQ (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_BLE (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_DIV (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_MOD (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_GCD (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_LAND (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_LOR (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_XOR (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_SHIFT_LEFT (by decide) ?_
  refine specR_pinRun hok (fun t ht => Inv.sr ht) PIN_NAT_SHIFT_RIGHT (by decide) ?_
  refine specR_assignI eqW (.const 0) 0 (by decide) rfl ?_
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_PRED) _ (by decide) rfl (pin_cell hok PIN_NAT_PRED (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_PRED]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap1I ra hok hc.ap eqL1 (vv npN) (vv eqZ) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap1I ra hok hc.ap eqL2 (vv npN) (vv eqSX) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_congr (m' := pure ([(l2, x), (l1, z)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL2, eqX), (eqL1, eqZ)] [(l2, x), (l1, z)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_ADD) _ (by decide) rfl (pin_cell hok PIN_NAT_ADD (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_ADD]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap2I ra hok hc.ap eqL1 (vv npN) (vv eqX) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL2 (vv npN) (vv eqX) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqR1 (vv npN) (vv eqX) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r1 _ => ?_)
    refine specR_ap1I ra hok hc.ap eqR2 (vv eqSN) (vv eqR1) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r2 _ => ?_)
    refine specR_congr (m' := pure ([(l2, r2), (l1, x)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL2, eqR2), (eqL1, eqX)] [(l2, r2), (l1, x)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_SUB) _ (by decide) rfl (pin_cell hok PIN_NAT_SUB (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_SUB]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap2I ra hok hc.ap eqL1 (vv npN) (vv eqX) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL2 (vv npN) (vv eqX) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqR1 (vv npN) (vv eqX) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r1 _ => ?_)
    refine specR_envLoadI eqA _ (C.PO + PIN_NAT_PRED) _ (by decide) rfl (pin_cell hok PIN_NAT_PRED (by decide)) ?_
    refine specR_ap1I ra hok hc.ap eqR2 (vv eqA) (vv eqR1) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r2 _ => ?_)
    refine specR_congr (m' := pure ([(l2, r2), (l1, x)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL2, eqR2), (eqL1, eqX)] [(l2, r2), (l1, x)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_MUL) _ (by decide) rfl (pin_cell hok PIN_NAT_MUL (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_MUL]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap2I ra hok hc.ap eqL1 (vv npN) (vv eqX) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL2 (vv npN) (vv eqX) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqR1 (vv npN) (vv eqX) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r1 _ => ?_)
    refine specR_envLoadI eqA _ (C.PO + PIN_NAT_ADD) _ (by decide) rfl (pin_cell hok PIN_NAT_ADD (by decide)) ?_
    refine specR_ap2I ra hok hc.ap eqR2 (vv eqA) (vv eqR1) (vv eqX) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r2 _ => ?_)
    refine specR_congr (m' := pure ([(l2, r2), (l1, z)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL2, eqR2), (eqL1, eqZ)] [(l2, r2), (l1, z)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_POW) _ (by decide) rfl (pin_cell hok PIN_NAT_POW (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_POW]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap2I ra hok hc.ap eqL1 (vv npN) (vv eqX) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap1I ra hok hc.ap eqL3 (vv eqSN) (vv eqZ) _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l3 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL2 (vv npN) (vv eqX) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqR1 (vv npN) (vv eqX) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r1 _ => ?_)
    refine specR_envLoadI eqA _ (C.PO + PIN_NAT_MUL) _ (by decide) rfl (pin_cell hok PIN_NAT_MUL (by decide)) ?_
    refine specR_ap2I ra hok hc.ap eqR2 (vv eqA) (vv eqR1) (vv eqX) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r2 _ => ?_)
    refine specR_congr (m' := pure ([(l2, r2), (l1, l3)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL2, eqR2), (eqL1, eqL3)] [(l2, r2), (l1, l3)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_BEQ) _ (by decide) rfl (pin_cell hok PIN_NAT_BEQ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_BEQ]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap2I ra hok hc.ap eqL1 (vv npN) (vv eqZ) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL2 (vv npN) (vv eqZ) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL3 (vv npN) (vv eqSX) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l3 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL4 (vv npN) (vv eqSX) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l4 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqR1 (vv npN) (vv eqX) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r1 _ => ?_)
    refine specR_congr (m' := pure ([(l4, r1), (l3, bF), (l2, bF), (l1, bT)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL4, eqR1), (eqL3, eqBF), (eqL2, eqBF), (eqL1, eqBT)] [(l4, r1), (l3, bF), (l2, bF), (l1, bT)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_envLoadI eqP _ (C.PO + PIN_NAT_BLE) _ (by decide) rfl (pin_cell hok PIN_NAT_BLE (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_BLE]!)) (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    refine specR_ap2I ra hok hc.ap eqL1 (vv npN) (vv eqZ) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l1 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL2 (vv npN) (vv eqSX) (vv eqZ) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l2 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqL3 (vv npN) (vv eqSX) (vv eqSY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun l3 _ => ?_)
    refine specR_ap2I ra hok hc.ap eqR1 (vv npN) (vv eqX) (vv eqY) _ _ _ (by decide) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (by simp +decide [sev, Env.get, ctxEnv]) (fun r1 _ => ?_)
    refine specR_congr (m' := pure ([(l3, r1), (l2, bF), (l1, bT)].reverse ++ [])) (by simp) (mkR_spec C hok _ (by decide) (by decide) [(eqL3, eqR1), (eqL2, eqBF), (eqL1, eqBT)] [(l3, r1), (l2, bF), (l1, bT)] rfl [] C.H 0 _ _ (List.prefix_refl _) rfl (by simp +decide [sev, Env.get, ctxEnv]) (fun i hi hv => by rcases i with _ | _ | _ | _ | i <;> simp +decide [Env.get, ctxEnv] at hi hv ⊢ <;> omega) (by decide))
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `substConst0Pairs` -/

def fSubs := ofString "substConst0Pairs"
def ssParams : List MlS := [npN, npR, eqW]
def ssLocals : List MlS := [sbA, sbB, sbX, sbY, sbZ, eqV]

def ssBody (C : Ctx) : ProgHOL 64 := prologue ssLocals
  (.ite (.cmp .equal (vv eqW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (.seq (.assign .local sbB (.load .one (.op .add [vv eqW, .const 8])))
  (.seq (.assign .local sbZ (.load .one (.op .add [vv eqW, .const 16])))
  (callX sbX fSub [.const (BitVec.ofNat 64 coreWalkFuel), vv sbA, vv npN, vv npR]
  (callX sbY fSub [.const (BitVec.ofNat 64 coreWalkFuel), vv sbB, vv npN, vv npR]
  (callX sbZ fSubs [vv npN, vv npR, vv sbZ]
  (alloc3 C eqV (vv sbX) (vv sbY) (vv sbZ) (.return (vv eqV))))))))))

structure SsCodes (C : Ctx) : Prop where
  sb : SbCodes C
  self : C.code.lookup fSubs = some (ssParams.map (fun p => (p, ShapeHOL.one)), ssBody C, .one)

section
variable {σ : Type}

theorem ss_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ssLocals → (ctxEnv C ++ ssParams.zip vals).get x = none :=
  Knot.params_none C ssLocals ssParams vals (by decide) (by decide)

/-- **`substConst0Pairs`** at the checker's walk fuel. -/
theorem ss_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SsCodes C) (n : NIdx)
    (r : EIdx) : ∀ (L : List (EIdx × EIdx)) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      PairList C.HB H w L →
      SpecR (σ := σ) (Pre (ctxH C H) s (ssParams.zip [Enc.idxW n, Enc.idxW r, w])) (ssBody C) s
        (substConst0Pairs n r L) (PostPL (ctxH C H))
  | [], w, H, s, hp, hl => by
    refine specR_prologue (postPL_locals _) (ss_none _ _) ?_
    simp only [PairList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ssParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (a, b) :: L, w, H, s, hp, hl => by
    obtain ⟨o, w', rfl, h0, h1, h2, hL⟩ := hl
    refine specR_prologue (postPL_locals _) (ss_none _ _) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ssParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, ssParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sbB _ (o + 1) _ h1 (by decide)
      (by simp +decide [sev, Env.get, ssParams, ctxEnv]; exact cellA_add8 C o) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sbZ _ (o + 2) _ h2 (by decide)
      (by simp +decide [sev, Env.get, ssParams, ctxEnv]; exact cellA_add_ofNat C o 2) ?_
    simp only [substConst0Pairs, bind_assoc]
    refine ILP.callE_spec sbX fSub sbParams [.const (BitVec.ofNat 64 coreWalkFuel), vv sbA, vv npN, vv npR]
      (sbBody (ctxH C H)) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW a, Enc.idxW n, Enc.idxW r] (by decide) rfl
      (by decide) hc.sb.self ⟨rfl, by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, ssParams, ctxEnv],
        by simp +decide [sev, Env.get, ssParams, ctxEnv], trivial⟩
      (sb_spec ra (ctxH C H) hokH (by ctx_tr hc.sb) n r _ CV.coreWalkFuel_lt s a) (fun a' s1 => ?_)
    refine ILP.callE_spec sbY fSub sbParams [.const (BitVec.ofNat 64 coreWalkFuel), vv sbB, vv npN, vv npR]
      (sbBody (ctxH C H)) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b, Enc.idxW n, Enc.idxW r] (by decide) rfl
      (by decide) hc.sb.self ⟨rfl, by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, ssParams, ctxEnv],
        by simp +decide [sev, Env.get, ssParams, ctxEnv], trivial⟩
      (sb_spec ra (ctxH C H) hokH (by ctx_tr hc.sb) n r _ CV.coreWalkFuel_lt s1 b) (fun b' s2 => ?_)
    refine specR_callNIH (C := ctxH C H) sbZ fSubs ssParams [vv npN, vv npR, vv sbZ] (ssBody C)
      [Enc.idxW n, Enc.idxW r, w'] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get, ssParams, ctxEnv], by simp +decide [sev, Env.get, ssParams, ctxEnv],
        by simp +decide [sev, Env.get], trivial⟩
      (PostPL (ctxH C H)) (fun L' w _ H' => PairList C.HB H' w L')
      (fun L' w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ssParams _ rfl hlk)
        (ss_spec ra C hok hc n r L w' H s2 hp hL))
      (fun L' wL s3 H3 hp3 hl3 => ?_)
    refine specR_alloc3I (ctxOK_H hok H3) eqV (vv sbX) (vv sbY) (vv sbZ) (Enc.idxW a') (Enc.idxW b') wL (by decide)
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get])
      (fun _ => by simp +decide [sev, Env.get]) (fun H4 ws hp4 hws => ?_)
    obtain ⟨g0, g1, g2⟩ := img3_get H4 ws (Enc.idxW a') (Enc.idxW b') wL hws
    have h5 := img3_prefix H4 ws (Enc.idxW a') (Enc.idxW b') wL hws
    have hp45 : H3 <+: _ := (hp4 : H3 <+: H4).trans h5
    refine specR_congr (m' := pure ((a', b') :: L')) (by simp) ?_
    exact specR_returnI _ (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, hp3.trans hp45, ⟨H4.length, wL, rfl, g0, g1, g2, pairList_mono hp45 L' wL hl3⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `checkStructuralNatPin` -/

def npV := ofString "np_v"
def fNp := ofString "natPin"
def npParams : List MlS := [npC, npV]
def npLocals : List MlS := [npN, eqW, npR]

/-- The gate: the reads at the pushed environment, then (at the environment without the definition) the
equations, the operation replaced by its value, and their certification. -/
def npBody : ProgHOL 64 := prologue npLocals
  (callX npR fNg [vv npC]
  (.seq (.assign .local npN (.load .one (vv npC)))
  (callX eqW fEqs [vv npN]
  (callX eqW fSubs [vv npN, vv npV, vv eqW]
  (callX npR fCeq [vv eqW, .const 2]
  (.ite (.cmp .equal (vv npR) (.const 0)) hang (.return (.const 0))))))))

/-- The code the gate calls. -/
structure NpCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  ng : NgCodes C
  eq : EqsCodes C
  ss : SsCodes C
  k : KCodes C Comp.kBodies
  ac : Comp.AllCodes mode C
  fng : C.code.lookup fNg = some ([npC].map (fun p => (p, ShapeHOL.one)), ngBody, .one)
  feqs : C.code.lookup fEqs = some ([npN].map (fun p => (p, ShapeHOL.one)), eqsBody C, .one)
  fceq : C.code.lookup fCeq = some (ceqParams.map (fun p => (p, ShapeHOL.one)), ceqBody, .one)

/-- The environment the gate hands back: the pushed definition popped, the flags set back. -/
def feBack (fe : IFEnv) (ci : IConstantInfo) : IFEnv :=
  ((fe.push ci).popTemp ci.name fe.idx[ci.name]?).setFlags fe.natLit fe.strLit

theorem idx_popTemp' (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) :
    ((fe.push ci).popTemp ci.name fe.idx[ci.name]?).idx[n]? = fe.idx[n]? := by
  simp only [IFEnv.popTemp_idx, IFEnv.push_idx]
  cases hp : fe.idx[ci.name]? with
  | some r =>
    simp only [Std.HashMap.getElem?_insert]
    by_cases hb : (ci.name == n) = true
    · obtain rfl : ci.name = n := by simpa using hb
      simp [hp]
    · simp [hb]
  | none =>
    simp only [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert]
    by_cases hb : (ci.name == n) = true
    · obtain rfl : ci.name = n := by simpa using hb
      simp [hp]
    · simp [hb]

theorem feBack_find (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) : (feBack fe ci).find? n = fe.find? n := by
  unfold feBack
  rw [IFEnv.setFlags_find?, IFEnv.find?_eq, IFEnv.find?_eq, idx_popTemp', IFEnv.popTemp_base, IFEnv.push_base]

theorem feBack_rawTable (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) :
    (feBack fe ci).rawTable? n = fe.rawTable? n := by
  unfold feBack; rw [IFEnv.setFlags_rawTable?, ← IFEnv.rawTable?_push fe ci n]; rfl

theorem feBack_findTable (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) :
    (feBack fe ci).findTable? n = fe.findTable? n := by
  unfold IFEnv.findTable?; rw [feBack_find, feBack_rawTable]

theorem feBack_base (fe : IFEnv) (ci : IConstantInfo) : (feBack fe ci).base = fe.base := by
  unfold feBack
  show ((fe.push ci).popTemp ci.name fe.idx[ci.name]?).base = fe.base
  rw [IFEnv.popTemp_base, IFEnv.push_base]

section
variable {σ : Type}

/-- After the gate: the environment handed back answers as `C`'s, at a grown heap. -/
def PostNP (C : Ctx) (fe : IFEnv) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxFe (ctxH C H') fe) s' st ∧ (∀ m, fe.find? m = C.fe.find? m) ∧
    (∀ m, fe.rawTable? m = C.fe.rawTable? m) ∧ fe.natLit = C.fe.natLit ∧ fe.strLit = C.fe.strLit ∧
    fe.base = C.fe.base

theorem postNP_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNP C a w s' st → PostNP C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hsr, h⟩ => ⟨H', hp, sr_of_eq hsr rfl rfl rfl rfl, h⟩

theorem np_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ npLocals → (ctxEnv C ++ npParams.zip vals).get x = none :=
  Knot.params_none C npLocals npParams vals (by decide) (by decide)

/-- **`checkStructuralNatPin`**. -/
theorem np_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : NpCodes mode C) (hs : C.side = false) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s (npParams.zip [cellA C q, Enc.idxW v])) npBody s
      (checkStructuralNatPin mode C.fe (.defnInfo cv v hint) cv.name) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (np_none C _) ?_
  set ci : IConstantInfo := .defnInfo cv v hint with hci
  unfold checkStructuralNatPin
  simp only [bind_assoc]
  refine specR_callNIH (C := C) npR fNg [npC] [vv npC] ngBody [cellA C q] (by decide) rfl (by decide) hc.fng
    ⟨by simp +decide [Env.get, npParams, ctxEnv], trivial⟩ (PostNG C v) (fun a _ _ _ => v = a)
    (fun a w s' st ⟨ha, H', hp', hsr⟩ => ⟨H', hp', ha.symm, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [npC] _ rfl hlk)
      (ng_spec ra C hok hc.ng s cv v hint q o hn hl ht hb hlen))
    (fun a w s1 H1 hp1 ha => ?_)
  subst ha
  -- the environment without the definition
  have hfeB : feBack C.fe ci = ((C.fe.push ci).popTemp cv.name C.fe.idx[cv.name]?).setFlags C.fe.natLit C.fe.strLit :=
    rfl
  rw [← hfeB]
  set C1 := ctxFe (ctxH C H1) (feBack C.fe ci) with hC1
  have hok1 : CtxOK C1 := ctxOK_fe (ctxOK_H hok H1) (feBack_find C.fe ci) (feBack_findTable C.fe ci)
  have hlit : litW (feBack C.fe ci) = litW C.fe := rfl
  refine fun t ht' => (?_ : SpecR (σ := σ) (Inv C1 s1 _ [] (ctxLocals ++ npLocals)) _ s1 _ (PostNP C)) t
    ⟨sr_fe ht'.sr hlit (envDen_congr (feBack_find C.fe ci) (feBack_findTable C.fe ci) ht'.sr.envd), ht'.env,
      ht'.mem, ht'.decl⟩
  refine UD.specR_heapLoadI' (C := C1) npN _ q _ (get_prefix hn hp1) (by decide)
    (by simp +decide [Env.get, npParams, ctxEnv]; rfl) ?_
  have hcE : EqsCodes C1 := by ctx_tr hc.eq
  refine specR_callNIH (C := C1) eqW fEqs [npN] [vv npN] (eqsBody C1) [Enc.idxW cv.name] (by decide) rfl (by decide)
    hc.feqs ⟨by simp +decide [Env.get], trivial⟩ (PostPL C1) (fun L w _ H' => PairList C.HB H' w L)
    (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [npN] _ rfl hlk) (eqs_spec ra C1 hok1 hcE s1 cv.name))
    (fun L w s2 H2 hp2 hl2 => ?_)
  have hcS : SsCodes C1 := by ctx_tr hc.ss
  refine specR_callNIH (C := ctxH C1 H2) eqW fSubs ssParams [vv npN, vv npV, vv eqW] (ssBody C1)
    [Enc.idxW cv.name, Enc.idxW v, w] (by decide) rfl (by decide) hcS.self
    ⟨by simp +decide [Env.get], by simp +decide [Env.get, npParams, ctxEnv], by simp +decide [Env.get], trivial⟩
    (PostPL (ctxH C1 H2)) (fun L w _ H' => PairList C.HB H' w L)
    (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ssParams _ rfl hlk)
      (ss_spec ra C1 hok1 hcS cv.name v L w H2 s2 hp2 hl2))
    (fun L' w' s3 H3 hp3 hl3 => ?_)
  have hac1 : Comp.AllCodes mode C1 := by
    have hl : ∃ r : List NIdx, C1.fe.base.lits = Str.bytePins.map (fun i => C1.pins.names[i]!) ++ r := by
      obtain ⟨r, hr⟩ := hc.ac.lits
      exact ⟨r, (congrArg (fun b => b.lits) (feBack_base C.fe ci)).trans hr⟩
    exact ⟨by ctx_tr hc.ac.wcE, by ctx_tr hc.ac.wb, by ctx_tr hc.ac.wc, by ctx_tr hc.ac.ib, by ctx_tr hc.ac.ibio, by ctx_tr hc.ac.bq, by ctx_tr hc.ac.raw, by ctx_tr hc.ac.bs, by ctx_tr hc.ac.bg, by ctx_tr hc.ac.prc, by ctx_tr hc.ac.ljc, by ctx_tr hc.ac.lbf, hl⟩
  refine specR_fnB (C := ctxH C1 H3) (ceq_fn hok1 (defeqFns_of ra hok1 (by ctx_tr hc.k) hac1 hs) hc.fceq 2
    (by decide) L' w' H3 (hp2.trans hp3) hl3) npR _ (by decide) ⟨by simp +decide [Env.get], rfl, trivial⟩ (fun b s4 H4 hp4 => ?_)
  refine specR_ifI _ (boolW (!b)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h => ?_)
  have e : b = true := by cases b <;> simp_all [boolW]
  subst e
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
  exact specR_returnI _ 0 rfl (fun tt htt => ⟨H4, hp1.trans (hp2.trans (hp3.trans hp4)), sr_of_eq htt.sr rfl rfl rfl rfl,
    feBack_find C.fe ci, feBack_rawTable C.fe ci, rfl, rfl, feBack_base C.fe ci⟩)

end

/-! ## The gate at a definition: only at the seven names -/

def fNpm := ofString "natPinAt"
def npmLocals : List MlS := [npN, npR]

def npmBody (C : Ctx) : ProgHOL 64 := prologue npmLocals
  (.seq (.assign .local npN (.load .one (vv npC)))
  (callX npR fPim [vv npN, .const (BitVec.ofNat 64 PIN_NAT_PRED), .const (BitVec.ofNat 64 (PIN_NAT_BLE + 1))]
  (.ite (.cmp .equal (vv npR) (.const 0)) (.return (.const 0))
  (callX npR fNp [vv npC, vv npV] (.return (.const 0))))))

structure NpmCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  np : NpCodes mode C
  pim : C.code.lookup fPim = some (pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one)
  fnp : C.code.lookup fNp = some (npParams.map (fun p => (p, ShapeHOL.one)), npBody, .one)

theorem natOpNames_contains {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (n : NIdx) :
    natOpNames s = .ok ((List.range' PIN_NAT_PRED 7).map (fun i => C.pins.names[i]!), s) ∧
    ((List.range' PIN_NAT_PRED 7).map (fun i => C.pins.names[i]!)).contains n = pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) n := by
  refine ⟨?_, rangeL_contains' C PIN_NAT_PRED 7 n⟩
  exact natOpNames_run hok hp

theorem natOp_dist {β : Type} (m : AM (List NIdx)) (n : NIdx) (A : AM IFEnv) (fe : IFEnv) (K : IFEnv → AM β)
    (s : AState) :
    (m >>= fun x => if x.contains n = true then A >>= K else K fe) s =
      ((m >>= fun x => if x.contains n = true then A else pure fe) >>= K) s := by
  rw [bind_assoc]
  exact bind_fun_congr _ _ _ (fun x => by split <;> simp) s

theorem natOp_dist2 {β γ : Type} (m : AM (List NIdx)) (n : NIdx) (A : AM IFEnv) (fe : IFEnv) (K : IFEnv → AM β)
    (F : β → AM γ) (s : AState) :
    (m >>= fun x => (if x.contains n = true then A >>= K else K fe) >>= F) s =
      ((m >>= fun x => if x.contains n = true then A else pure fe) >>= fun y => K y >>= F) s := by
  rw [bind_assoc]
  exact bind_fun_congr _ _ _ (fun x => by split <;> simp [bind_assoc]) s

section
variable {σ : Type}

theorem npm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ npmLocals → (ctxEnv C ++ npParams.zip vals).get x = none :=
  Knot.params_none C npmLocals npParams vals (by decide) (by decide)

/-- **The gate at a definition**: the seven structural names take `checkStructuralNatPin`, every other name
passes the environment through. -/
theorem npm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : NpmCodes mode C) (hs : C.side = false) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s (npParams.zip [cellA C q, Enc.idxW v])) (npmBody C) s
      (do
        let l ← natOpNames
        if l.contains cv.name = true then checkStructuralNatPin mode C.fe (.defnInfo cv v hint) cv.name
        else pure C.fe) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (npm_none C _) ?_
  refine UD.specR_heapLoadI' (C := C) npN _ q _ hn (by decide) (by simp +decide [Env.get, npParams, ctxEnv]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨hrun, hcont⟩ := natOpNames_contains hok ht0.sr.pins cv.name
  refine specR_runBind hrun ?_
  rw [hcont]
  refine specR_callPure (C := C) npR fPim pmParams [vv npN, .const (BitVec.ofNat 64 PIN_NAT_PRED), .const (BitVec.ofNat 64 (PIN_NAT_BLE + 1))] (pimBody C)
    [Enc.idxW cv.name, BitVec.ofNat 64 PIN_NAT_PRED, BitVec.ofNat 64 (PIN_NAT_BLE + 1)] (pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) cv.name) (by decide) rfl (by decide) hc.pim
    ⟨(by simp +decide [Env.get, ctxEnv]), rfl, rfl, trivial⟩ (PostB C) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
      (pim_spec C hok hc.pim s cv.name (PIN_NAT_BLE + 1) (by decide) _ PIN_NAT_PRED C.H (List.prefix_refl _) rfl (by decide)))
    (fun w H1 hp1 hw => ?_)
  subst hw
  refine specR_ifI _ (boolW (!pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) cv.name)) (by simp +decide [sev, Env.get]; exact eqz_w _)
    (fun h => ?_) (fun h => ?_)
  · have e : pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) cv.name = false := by cases e : pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) cv.name <;> simp_all [boolW]
    rw [e]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl⟩)
  have e : pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) cv.name = true := by cases e : pinIn C PIN_NAT_PRED (PIN_NAT_BLE + 1) cv.name <;> simp_all [boolW]
  rw [e, ite_eq_left rfl]
  refine specR_congr (m' := checkStructuralNatPin mode C.fe (.defnInfo cv v hint) cv.name >>= fun fe => pure fe)
    (by simp) ?_
  refine specR_callNC (C := ctxH C H1) npR fNp npParams [vv npC, vv npV] npBody [cellA C q, Enc.idxW v] (by decide) rfl
    (by decide) hc.fnp ⟨by simp +decide [Env.get, npParams, ctxEnv], by simp +decide [Env.get, npParams, ctxEnv], trivial⟩
    (PostNP (ctxH C H1)) (fun a _ _ C' => ∃ H', C' = ctxFe (ctxH C H') a ∧ H1 <+: H' ∧ (∀ m, a.find? m = C.fe.find? m) ∧
      (∀ m, a.rawTable? m = C.fe.rawTable? m) ∧ a.natLit = C.fe.natLit ∧ a.strLit = C.fe.strLit ∧ a.base = C.fe.base)
    (fun a w s' st ⟨H', hp', hsr, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨H', rfl, hp', h1, h2, h3, h4, h5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu npParams _ rfl hlk)
      (np_spec ra mode (ctxH C H1) (ctxOK_H hok H1) (by ctx_tr hc.np) hs s cv v hint q o (get_prefix hn hp1)
        (get_prefix hl hp1) (get_prefix ht hp1) (blkAt_mono hb hp1) hlen))
    (fun a w s2 C2 ⟨H2, eC, hp2, h1, h2, h3, h4, h5⟩ => ?_)
  subst eC
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp1.trans hp2, sr_of_eq ht.sr rfl rfl rfl rfl, h1, h2, h3, h4, h5⟩)

end

end ConPanqueque.T.Decl
