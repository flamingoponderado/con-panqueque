import ConPanqueque.Lift.Trial.McNat2
import ConPanqueque.Lift.Trial.McRb

/-!
# Trial: `m_addsucc`

`x + (k + 1)` is the successor of `x + k`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2 bools2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}

/-- `SuccP K X Y x`: the word is a value of which `K X Y` is the successor. -/
def SuccP (F : Val) (x : W) (_ : MSt) (I : IdMap) (fs : State) : Prop := ∃ v, VOK fs v ∧ x = I.V v ∧ Fact fs F (.app (.const natSuccName []) [absV fs v])

theorem eqvs2 {env : ConLeche.Env} {a b c d : Val} (h : Eqv env a b) (h' : Eqv env c d) : Eqvs env [a, c] [b, d] := eqvs_of rfl fun t x y h1 h2 => by
  match t with
  | 0 => cases h1; cases h2; exact h
  | 1 => cases h1; cases h2; exact h'
  | t + 2 => exact nomatch h1
theorem eqvs1 {env : ConLeche.Env} {a b : Val} (h : Eqv env a b) : Eqvs env [a] [b] := eqvs_of rfl fun t x y h1 h2 => by
  match t with
  | 0 => cases h1; cases h2; exact h
  | t + 1 => exact nomatch h1

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **`m_addsucc`.** -/
theorem addsucc_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {c : Nat} {K : Name} (hc : c < 2 ^ 27) (hcn : fs.atoms.name c = K)
    {o : W} (hop : ld8 C s.mem (272730423296 + nw c) = some o) (hK : o = 1 → natAddName = K) (hadd : ∀ env, EnvAt env fs → (env.find? K).isSome = true) (hlo : SSBn + 8 ≤ b.toNat)
    {r1 r2 : W} {V1 V2 : Val} (hw1 : ld32 C s.mem (b - 4) = some r1) (hw2 : ld32 C s.mem (b - 8) = some r2) (hr1 : RefM ty.pool.ms.at_ I fs r1 V1) (hr2 : RefM ty.pool.ms.at_ I fs r2 V2)
    (hrea : Rea v0 fs (.app (.const K []) [V1, V2])) :
    wp (Nm.l_m_addsucc C (nw c) b) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b fun w σm I' fs' => w = 0 ∨ SuccP (.app (.const K []) [V1, V2]) w σm I' fs') X s := by
  have hN := Nat.le_of_lt h.clk
  have hwf := h.wf
  have hP := h.pre.pre
  have ht := hP.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have thi := ht.hi
  have tal := ht.al
  have b4 : (b - 4).toNat = b.toNat - 4 := by rw [BitVec.toNat_sub, show (4 : W).toNat = 4 from rfl]; omega
  have b8 : (b - 8).toNat = b.toNat - 8 := by rw [BitVec.toNat_sub, show (8 : W).toNat = 8 from rfl]; omega
  have p4 : (b + 4).toNat = b.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
  have p8 : (b + 8).toNat = b.toNat + 8 := by rw [BitVec.toNat_add, show (8 : W).toNat = 8 from rfl]; omega
  have hrea1 : Rea v0 fs V1 := hrea.arg List.mem_cons_self
  have hrea2 : Rea v0 fs V2 := hrea.arg (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  obtain ⟨fl, f1, f2⟩ := (H.cfg hP.tab).natLit
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  unfold Nm.l_m_addsucc
  show wp (Nm.s_m_addsucc C _ _).1 _ _ _
  dsimp only [Nm.s_m_addsucc]
  have no : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (fun w σm I' fs' => w = 0 ∨ SuccP (.app (.const K []) [V1, V2]) w σm I' fs') 0 s := ⟨ty, I, fs, h.pre.refl b, .inl rfl⟩
  refine wp_ev (by exact hop) (wp_ite (fun _ => wp_pure no) fun q => ?_)
  obtain rfl : natAddName = K := hK (Classical.byContradiction q)
  refine wp_ev (by exact f1) (wp_ite (fun _ => wp_pure no) fun q0 => ?_)
  have hnl : fs.cfg.natLit = true := by
    cases hn : fs.cfg.natLit with
    | true => rfl
    | false => exact absurd (f2.mpr hn) q0
  have hpin := h.pre.pin (Sx := Sx) (v0 := v0) (s' := s.dec) H.env H.ma hle hW hmp rfl rfl
  refine wp_ev (by exact hw2) (wp_retS ?_)
  rw [Fd_mforce hctx]
  refine wp_callC hN (fun hc => M.force v0 _ b s.dec I fs r2 V2 (hpin.ini h.v0 hc) (hpin.ref hwf hr2) hrea2) fun y s1 hc1 hw => ?_
  obtain ⟨ty1, I1, fs1, hm1, R, hR, hFy⟩ := hw
  have hm1 := hpin.trans hm1 (Nat.le_refl _)
  have no1 : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (fun w σm I' fs' => w = 0 ∨ SuccP (.app (.const natAddName []) [V1, V2]) w σm I' fs') 0 s1 := ⟨ty1, I1, fs1, hm1, .inl rfl⟩
  refine wp_ite (fun _ => wp_pure no1) fun q1 => wp_ite (fun _ => wp_pure no1) fun q2 => ?_
  have q1 : 2 ^ 31 ≤ y.toNat := Nat.le_of_not_lt fun c => q1 (is_lit.mpr c)
  -- the second operand is the number `k + 1`
  obtain ⟨k, hk, rfl⟩ : ∃ k, y.toNat = 2 ^ 31 + (k + 1) ∧ R = .lit (.natVal (k + 1)) := by
    cases hR with
    | lit h1 h2 =>
      have : y.toNat ≠ 2 ^ 31 := fun e => q2 (BitVec.eq_of_toNat_eq e)
      exact ⟨y.toNat - 2 ^ 31 - 1, by omega, by rw [show y.toNat - 2 ^ 31 - 1 + 1 = y.toNat - 2 ^ 31 by omega]⟩
    | val hv hx => have := (hm1.pre.pre.v28 hv).2; rw [← hx] at this; omega
    | cell hi hx _ => rw [hx, cref_toNat (by omega)] at q1; omega
  have hy32 : y.toNat < 2 ^ 32 := (hm1.pre.pre.ref32 hR).1
  have hwf1 := hm1.pre.pre.wf
  have fA : ∀ {fs2 : State}, Later fs1 fs2 → Fact fs2 (.app (.const natAddName []) [V1, V2]) (.app (.const natAddName []) [V1, .lit (.natVal (k + 1))]) := fun hl env q =>
    .addArg (q.nat (hl.nat (hm1.later.nat hnl))) (hadd env (q.back (hm1.later.trans hl))) (hFy.later hl hwf1 env q)
  -- the first operand
  refine wp_ev (a := r1) (by show ld32 C s1.mem _ = _; rw [hm1.keep _ (by omega) (by omega) (by omega)]; exact hw1) (wp_popS ?_)
  rw [Fd_mrb hctx]
  refine wp_callC hc1 (fun hc => M.rb v0 _ b s1.dec I1 fs1 r1 V1 (hm1.dc.ini h.v0 hc) (hm1.dc.ref hwf hr1) (hm1.rea hwf h.v0 hrea1)) fun w1 s2 hc2 hw => ?_
  obtain ⟨ty2, I2, fs2, hm2, a, ha, rfl, hae⟩ := hw
  have hm12 := hm1.dc.trans hm2 (Nat.le_refl _)
  refine wp_ite (fun q3 => wp_pure ?_) fun q3 => ?_
  · obtain rfl : k = 0 := by rw [q3, show (2147483649 : W).toNat = 2 ^ 31 + 1 from rfl] at hk; omega
    refine ⟨ty2, I2, fs2, hm12, .inr ⟨a, ha, rfl, (fA hm2.later).trans fun env q => ?_⟩⟩
    exact (MRed.addOne (q.nat (hm12.later.nat hnl)) (hadd env (q.back hm12.later))).trans (NM.Eqv.app (.refl _) (eqvs1 (hae env q))).red
  -- the smaller sum
  have k1 : 0 < k := Nat.pos_of_ne_zero fun e => q3 (BitVec.eq_of_toNat_eq (by rw [hk, e]; rfl))
  have fS : ∀ {fs' : State}, Later fs2 fs' → Fact fs' (.app (.const natAddName []) [V1, V2]) (.app (.const natSuccName []) [.app (.const natAddName []) [V1, .lit (.natVal k)]]) := fun hl =>
    (fA (hm2.later.trans hl)).trans fun env q => .addSucc (q.nat ((hm12.later.trans hl).nat hnl)) (hadd env (q.back (hm12.later.trans hl)))
  have hyk : y - 1 = nw k ||| 2147483648 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl, hk, BitVec.toNat_or, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have hreaK : Rea v0 fs2 (.lit (.natVal k)) :=
    (((hm12.rea hwf h.v0 hrea).fact (fS (.refl _))).arg List.mem_cons_self).arg (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  refine wp_popS ?_
  rw [Fd_mrb hctx, hyk]
  refine wp_callC hc2 (fun hc => M.rb v0 _ b s2.dec I2 fs2 _ (.lit (.natVal k)) (hm12.dc.ini h.v0 hc) (lit_ref (by omega)) hreaK) fun w2 s3 hc3 hw => ?_
  obtain ⟨ty3, I3, fs3, hm3, d, hd, rfl, hde⟩ := hw
  have hm13 := hm12.dc.trans hm3 (Nat.le_refl _)
  -- the constant
  refine wp_popS (wp_call ?_)
  have hcst : wp (Nm.l_mk_const C (nw c) 0) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty3 s3.dec I3 fs3 b (ValR (.const (fs3.atoms.name c) (fs3.atoms.lvls 0)))) X s3.dec := by
    unfold Nm.l_mk_const
    show wp (Nm.s_mk_const C _ _).1 _ _ _
    dsimp only [Nm.s_mk_const]
    exact wp_retS (wp_call ((const_rb H (hm3.dc.pre.same (Sx := Sx) (v0 := v0) b (s' := s3.dec.dec) rfl rfl).pre hc hm13.pre.pre.wf.atoms.nls (by decide)).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
  refine hcst.imp ?_ fun _ _ _ x => wp_throw x
  intro w3 s4 hw
  obtain ⟨ty4, I4, fs4, hm4, f, hf, rfl, hfe⟩ := hw
  have hm34 := hm3.dc.trans hm4 (Nat.le_refl _)
  have hm14 := hm12.dc.trans hm34 (Nat.le_refl _)
  have hnm : fs3.atoms.name c = natAddName := by rw [hm13.later.atoms.name]; exact hcn
  rw [hnm, hm13.pre.pre.wf.atoms.lvls0] at hfe
  refine wp_ite (fun _ => wp_throw (hX _)) fun hg => ?_
  have hg : b.toNat ≤ SSE := by
    have : ¬ (148176367616 : W) < b := hg
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at this; omega
  have ho4 := hm4.pre.pre.ss
  have ht' : TopOK (b + 8) := ⟨by omega, by omega, by omega⟩
  have eV : ∀ x, VOK fs2 x → I4.V x = I2.V x := fun x hx => hm34.ext.V x hx.2
  have eV3 : ∀ x, VOK fs3 x → I4.V x = I3.V x := fun x hx => hm4.ext.V x hx.2
  have ha4 := hm34.vok ha
  have hd4 := hm4.vok hd
  have va := (hm4.pre.pre.v28 ha4).2
  have vd := (hm4.pre.pre.v28 hd4).2
  refine wp_st64 ho4.2 ?_
  obtain ⟨h5, -⟩ := hm4.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s4 with mem := upd1 s4.mem GSS (b + 8) }) H.env ht' rfl rfl
  obtain ⟨m1, g1, g2, g3, -, g5⟩ := h5.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := b) H.env tal ht.lo (by omega) (Nat.le_refl _) (I2.V a)
  have h6 := h5.trans (g5 { s4 with mem := m1 } rfl rfl) (Nat.le_refl _)
  obtain ⟨m2, l1, l2, l3, -, l5⟩ := h6.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := b + 4) H.env (by omega) (by omega) (by omega) (by omega) (I3.V d)
  have h7 := h6.trans (l5 { s4 with mem := m2 } rfl rfl) (Nat.le_refl _)
  refine wp_upd (by exact g1) (wp_upd (by exact l1) (wp_popS (wp_seqS (wp_call ?_))))
  have h8 := h7.dc
  have hA : ArgsAt C m2 b ([a, d].map I4.V) := by
    refine ⟨tal, by show _ + 4 * 2 < _; omega, fun j x q => ?_⟩
    match j with
    | 0 =>
      obtain rfl : I4.V a = x := Option.some.inj q
      show ld32 C m2 (slot4 b 0) = _
      rw [show slot4 b 0 = b from BitVec.eq_of_toNat_eq (by rw [slot4_toNat (n := 2) (by omega) (by decide)]; rfl), l3 b tal (ne_of_toNat (by omega)), g2, ← eV a ha, lo32_small (by omega)]
    | 1 =>
      obtain rfl : I4.V d = x := Option.some.inj q
      show ld32 C m2 (slot4 b 1) = _
      rw [show slot4 b 1 = b + 4 from BitVec.eq_of_toNat_eq (by rw [slot4_toNat (n := 2) (by omega) (by decide), p4]), l2, ← eV3 d hd, lo32_small (by omega)]
    | j + 2 => exact nomatch q
  refine (app_rb (Sx := Sx) (v0 := v0) H h8.pre (P := [a, d]) (Ds := [V1, .lit (.natVal k)]) hf hfe rfl (fun t x D q1 q2 => ?_) hA ht.lo).imp ?_ fun _ _ _ x => wp_throw x
  · match t with
    | 0 =>
      cases q1; cases q2
      exact ⟨ha4, by rw [hm34.later.absV hm2.pre.pre.wf ha.2]; exact hm34.feqv hae⟩
    | 1 =>
      cases q1; cases q2
      exact ⟨hd4, by rw [hm4.later.absV hm3.pre.pre.wf hd.2]; exact hm4.feqv hde⟩
    | t + 2 => exact nomatch q1
  intro w4 s5 hw
  obtain ⟨ty5, I5, fs5, hm5, v, hv, rfl, hve⟩ := hw
  have h9 := h8.trans hm5 (by omega)
  obtain ⟨h10, -⟩ := h9.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s5 with mem := upd1 s5.mem GSS b }) H.env ht rfl rfl
  have h11 := h9.trans h10 (Nat.le_refl _)
  refine wp_pure (wp_st64 hm5.pre.pre.ss.2 (wp_pure ⟨_, I5, fs5, (hm14.trans h11 (Nat.le_refl _)), .inr ⟨v, hv, rfl, ?_⟩⟩))
  exact (fS (hm34.later.trans h11.later)).trans fun env q => (NM.Eqv.app (.refl _) (eqvs1 (hve env q))).red
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.addsucc_wp
