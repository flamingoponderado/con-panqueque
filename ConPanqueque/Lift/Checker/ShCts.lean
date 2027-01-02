import ConPanqueque.Lift.Checker.ShSvc
import ConPanqueque.Lift.Checker.ShCt
import ConPanqueque.Lift.Checker.ProjLitWp
import ConPanqueque.Lift.Checker.NodeOk
import ConPanqueque.NM.L2.InstallG

/-!
# the stored constants, as the core uses them

**`Old`**: what is known of the old program's state when a check starts.
**`cts`**: then its table of constants, its cells and its functions on constants are what the core asks (`Cts`).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConPanqueque.Lift.Lvl (Reps RepsN LvA NmL DomL)
open ConPanqueque.Lift.Nf (LeqRep LeqOwn)
open ConPanqueque.Lift.Lit (CfgTab Flag tblIs opNs tblB str_tblB byte_tblB tblB_wp)
open ConPanqueque.Lift.Front (LitI litCells)
open ConPanqueque.Lift.Nd (MW WmN Cm)
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

variable {σ : Type}

/-- **What is known when a check starts**, at the memory `m0` and the atoms `A0`. -/
structure Old (C : Ctx) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (I : IdMap) (ns : Array NEnt) (ct : CTab) (cfg : LitCfg) (φ0 : HolFfiState σ) (m0 : W → W) (A0 : Atoms) (env : Env) (B : Nat) (D0 : Nat → Option Expr) : Prop where
  hA : DomAll C
  tab : CtTab C S Lp Rl nn m0 I A0 ct
  ok : CtOK' env ct cfg A0 ns
  cf : CfgTab C m0 φ0 A0 cfg ct
  inj : A0.Inj
  lits : LitI m0 A0 env
  rep : RepsN C S m0 A0
  sz : ns.size = nn
  hi : ∀ n, n < nn → (I.N n).toNat < N1
  dn : ∀ n, n < nn → (absN A0 ns n).hasFvar = false → D0 (I.N n).toNat = some (absN A0 ns n)
  perm : Perm m0 D0 A0 B
  mask : ∀ n e, D0 n = some e → ∃ M F, MW C m0 (nw n) M F ∧ Cm M F (NM.nmaskF e)
  wm : WmN m0

/-- The words read here are none of those that change. -/
theorem nwm {q : W} (h : (94489280512 ≤ q.toNat ∧ q.toNat < 105226698752) ∨ (68719476784 ≤ q.toNat ∧ q.toNat < 68719477760) ∨ (1073741824 ≤ q.toNat ∧ q.toNat < 1543503872) ∨ (2147483648 ≤ q.toNat ∧ q.toNat < 4026531840)) : ¬ Wm q := fun c => by
  rcases c with c | c | c | c
  · have := c.num; omega
  · have := c.num
    omega
  · unfold OwnK at c; omega
  · have := congrArg BitVec.toNat c; have r : Rem.toNat = 149253259296 := rfl; omega

theorem ld32_ex' {C : Ctx} (hA : DomAll C) (m : W → W) {a : W} (a4 : a.toNat % 4 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088) : ∃ w, ld32 C m a = some w := by
  have := align8_toNat a
  rw [ld32_eq C m a4, ite_eq_left (hA _ (by omega) (by omega) (by omega))]; exact ⟨_, rfl⟩

/-! ## Lists -/

theorem NRs.at_ {a : Atoms} {ns : Array NEnt} : ∀ {l : List Nat} {l' : List Expr}, NRs a ns l l' → l.length = l'.length ∧ ∀ (k : Nat) e, l'[k]? = some e → ∃ n, l[k]? = some n ∧ n < ns.size ∧ absN a ns n = e
  | [], [], _ => ⟨rfl, fun _ _ h => by simp at h⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | n :: l, e :: l', ⟨h, h'⟩ => by
    obtain ⟨g1, g2⟩ := NRs.at_ h'
    refine ⟨by simp [g1], fun k e' hk => ?_⟩
    cases k with
    | zero => obtain rfl : e = e' := by simpa using hk
              exact ⟨n, rfl, h⟩
    | succ k => exact g2 k e' (by simpa using hk)

theorem RulesR.at_ {a : Atoms} {ns : Array NEnt} {rP : Nat} : ∀ {l : List RuleEnt} {l' : List RecRule}, RulesR a ns rP l l' → l.length = l'.length ∧ ∀ (k : Nat) rl, l'[k]? = some rl → ∃ re, l[k]? = some re ∧
    (a.name re.ctor = rl.ctor ∧ re.nfields = rl.nfields ∧ re.body < ns.size ∧ absN a ns re.body = rl.rhs.lamBody (rP + rl.nfields) ∧ FireR a ns re rl)
  | [], [], _ => ⟨rfl, fun _ _ h => by simp at h⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | n :: l, e :: l', ⟨h, h'⟩ => by
    obtain ⟨g1, g2⟩ := RulesR.at_ h'
    refine ⟨by simp [g1], fun k e' hk => ?_⟩
    cases k with
    | zero => obtain rfl : e = e' := by simpa using hk
              exact ⟨n, rfl, h⟩
    | succ k => exact g2 k e' (by simpa using hk)

section
variable {C : Ctx} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {I : IdMap} {ns : Array NEnt} {ct : CTab} {cfg : LitCfg} {φ0 : HolFfiState σ} {m0 m : W → W} {A0 : Atoms} {env : Env} {B : Nat} {D0 : Nat → Option Expr} {g : Gs}

/-- The number of a node is a permanent term. -/
theorem Old.pt (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) {n k : Nat} {e : Expr} (hn : n < nn) (he : absN A0 ns n = e) (hf : e.hasFvar = false) (hk : e.looseBVarsBounded k = true) :
    Pt0 g (I.N n).toNat k e := ⟨h.hi n hn, i.perm _ _ (by have := h.dn n hn (by rw [he]; exact hf); rw [he] at this; exact this), hf, hk⟩

/-- **The table, at any state of the core.** -/
theorem Old.now (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) : CtTab C S Lp Rl nn m I g.A ct :=
  h.tab.keep rfl i.old.ext fun q hq => i.old.same q (nwm (.inl hq))

theorem rl_nat {r : W} {j : Nat} : r + BitVec.ofNat 64 j = nw (r.toNat + j) := by
  apply BitVec.eq_of_toNat_eq; rw [nw, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- **The row of a rule.** -/
theorem Old.rule (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) {r rP : Nat} {re : RuleEnt} {rl : RecRule} (hr : r < 2 ^ 25) (q : RuleRow C m I nn (nw r) re) (hl : re.fire ≠ 0 → re.lvls < g.A.nls)
    (e1 : A0.name re.ctor = rl.ctor) (e2 : re.nfields = rl.nfields) (e3 : absN A0 ns re.body = rl.rhs.lamBody (rP + rl.nfields)) (e4 : FireR A0 ns re rl)
    (w1 : rl.rhs.hasFvar = false) (w2 : rl.rhs.looseBVarsBounded 0 = true) (w3 : ∀ lvls pins, rl.fire = .nested lvls pins → ∀ pin ∈ pins, pin.hasFvar = false ∧ pin.looseBVarsBounded rP = true) : RlR (pq C S m0 A0 env B D0) m g r rP rl := by
  have nE : g.A.name = A0.name := i.old.ext.name
  have a1 := rlA (r := nw r) (k := 20) (by rw [nw64 (by omega)]; exact hr) (by decide)
  rw [nw64 (by omega), show (20 : W).toNat = 20 from rfl] at a1
  refine ⟨⟨_, q.ctor, q.ctorLt, by rw [nE]; exact e1⟩, ⟨by rw [← e2]; exact q.nf, by rw [← e2]; exact q.nfLt⟩, ⟨_, by rw [nw_self]; exact q.body, h.pt i q.bodyLt e3 (Expr.hasFvar_lamBody _ w1) (by have := Expr.looseBVarsBounded_lamBody (rP + rl.nfields) w2; rwa [Nat.zero_add] at this)⟩, ?_⟩
  unfold FireR at e4
  cases hf : rl.fire with
  | plain =>
    rw [hf] at e4
    obtain ⟨o, o1⟩ := ld32_ex' h.hA m (a := 104152956928 + nw r <<< (5 : Nat) + 20) (by omega) (by omega) (by omega)
    exact ⟨re.fire, re.lvls, o.toNat, q.fire, by dsimp only at e4; omega, q.lvls, by rw [nw_self]; exact o1, e4⟩
  | levels lvls =>
    rw [hf] at e4
    obtain ⟨f1, f2, f3⟩ := e4
    obtain ⟨o, o1⟩ := ld32_ex' h.hA m (a := 104152956928 + nw r <<< (5 : Nat) + 20) (by omega) (by omega) (by omega)
    exact ⟨re.fire, re.lvls, o.toNat, q.fire, by omega, q.lvls, by rw [nw_self]; exact o1, f1, hl (by omega), (i.old.ext.lvls _ f2).trans f3⟩
  | nested lvls pins =>
    rw [hf] at e4
    obtain ⟨f1, ⟨f2, f3⟩, f4⟩ := e4
    obtain ⟨o, o1, o2, o3, o4⟩ := q.pins f1
    obtain ⟨l1, l2⟩ := NRs.at_ f4
    refine ⟨re.fire, re.lvls, o, q.fire, by omega, q.lvls, o1, f1, hl (by omega), (i.old.ext.lvls _ f2).trans f3, by rw [← l1]; exact o2, by rw [← l1]; exact o3, fun k e hk => ?_⟩
    obtain ⟨n, n1, n2, n3⟩ := l2 k e hk
    obtain ⟨g1, g2⟩ := o4 k n n1
    obtain ⟨v1, v2⟩ := w3 _ _ hf e (List.mem_of_getElem? hk)
    exact ⟨_, by rw [nw_self]; exact g1, h.pt i g2 n3 v1 v2⟩

set_option maxHeartbeats 1600000 in
/-- **The row of a constant.** -/
theorem Old.row (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) {c : Nat} (hc : c < 2 ^ 27) :
    ∃ w, CnR (pq C S m0 A0 env B D0) m g c w (Rl c).toNat ∧ ((ct c).kind ≠ 0 → ld32 C m (94489280512 + nw w <<< (7 : Nat) + 12) = some (nw (Lp c)) ∧ Lp c < 2 ^ 32) := by
  obtain ⟨w0, hw, q⟩ := h.now i c hc
  have wl := q.lt
  have we : w0 = nw w0.toNat := (nw_self w0).symm
  generalize w0.toNat = w at wl we
  subst we
  have nE : g.A.name = A0.name := i.old.ext.name
  have ok := h.ok
  have hR := i.old.rep
  have kd := ok.kind c
  rw [← nE] at kd
  have some_k : ∀ {ci}, env.find? (g.A.name c) = some ci → (ct c).kind ≠ 0 := fun {ci} e => by rw [kd, e]; cases ci <;> simp [kindOf]
  refine ⟨w, ⟨hw, wl, by show _ = some (nw (kindOf (env.find? _))); rw [← kd]; exact q.kind.1, ?_, fun ci hci => ?_, fun cv v hint hci => ?_, fun cv nP nF T hci => ?_, fun cv mI rP isK rules hci => ?_, fun t ht => ?_⟩, fun _ => ⟨q.lps.1, ?_⟩⟩
  · obtain ⟨fl, f1, f2, f3⟩ := q.flags
    refine ⟨fl, f1, fun x => ?_, fun cv mI rP isK rules e => ?_, fun cv caps e => ?_⟩
    · have x := fun y => x (f2.2 y)
      have t := ok.tbl c
      rw [← nE] at t
      cases e1 : (ct c).tbl with
      | none => exact absurd e1 x
      | some v =>
        cases e2 : env.findTable? (g.A.name c) with
        | none => rw [e1, e2] at t; exact t.elim
        | some t => exact ⟨t, rfl⟩
    · dsimp only at e; rw [← ok.isk c cv mI rP isK rules (by rw [← nE]; exact e)]; exact f3
    · dsimp only at e
      obtain ⟨⟨fl', f1', f4, f5⟩, -⟩ := q.ind (by rw [kd, e]; rfl)
      obtain rfl := Option.some.inj (f1.symm.trans f1')
      rw [nE] at e
      rw [← ok.nz c cv caps e, ← (ok.ind c cv caps e).2.2]; exact ⟨f4, f5⟩
  · dsimp only at hci
    have k0 := some_k hci
    have wf := ok.wf.consts _ (Env.find?_mem hci)
    obtain ⟨r1, r2, r3, r4⟩ := q.gen k0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ok.gen c ci (by rw [← nE]; exact hci)
    have e5 : ∃ res, ld32 C m (94489280512 + nw w <<< (7 : Nat) + 24) = some (nw res) ∧ ((res = 4294967295 ∧ formerResSort ci.toConstantVal.type = none) ∨ res < g.A.nl ∧ formerResSort ci.toConstantVal.type = some (g.A.lvl res)) := by
      cases e : (ct c).res with
      | none => rw [e] at g6; exact ⟨4294967295, r1 e, .inl ⟨rfl, g6⟩⟩
      | some l => rw [e] at g6; obtain ⟨z1, z2, z3⟩ := r2 l e; exact ⟨l, z1, .inr ⟨z3, by rw [i.old.ext.lvl _ g6.1]; exact g6.2⟩⟩
    obtain ⟨res, s1, s2⟩ := e5
    exact ⟨Lp c, (I.N (ct c).ty).toNat, (ct c).arity, res, q.lps.1, by rw [← g1]; exact hR.2.1 _ _ q.lps.2, by rw [← g2]; exact q.nlps.1, by rw [nw_self]; exact r3, h.pt i r4 g4 wf.1 wf.2.2.2.1, q.arity.1, q.arity.2, fun n => by rw [g5]; exact piCount_iff, s1, s2⟩
  · dsimp only at hci
    have wf := ok.wf.consts _ (Env.find?_mem hci)
    obtain ⟨v1, -, -, v2⟩ := wf.2.2.2.2.1 _ _ _ rfl
    obtain ⟨z1, z2⟩ := q.val (by rw [kd, hci]; rfl)
    exact ⟨_, by rw [nw_self]; exact z1, h.pt i z2 (ok.defn c cv v hint (by rw [← nE]; exact hci)).2.2.2 v1 v2⟩
  · dsimp only at hci
    have k5 : (ct c).kind = 5 := by rw [kd, hci]; rfl
    obtain ⟨a1, a2, a3, a4, -⟩ := q.ctor k5
    obtain ⟨b1, b2⟩ := q.ctnf k5
    rw [nE] at hci
    obtain ⟨c1, c2, -⟩ := ok.ctor c cv nP nF T hci
    exact ⟨by rw [← c1]; exact a1, by rw [← c2]; exact b1, (ct c).induct, by rw [← c1]; exact a3, by rw [← c2]; exact b2, a4, a2, by rw [nE]; exact ok.induct c cv nP nF T hci⟩
  · dsimp only at hci
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := q.recu (by rw [kd, hci]; rfl)
    have wf := (ok.wf.consts _ (Env.find?_mem hci)).2.2.2.2.2 _ _ _ _ _ rfl
    rw [nE] at hci
    obtain ⟨-, -, c1, c2, -, c3⟩ := ok.recr c cv mI rP isK rules hci
    obtain ⟨l1, l2⟩ := RulesR.at_ c3
    refine ⟨by rw [← c1]; exact a1, by rw [← c1, ← c2]; exact a2, by rw [← c1]; exact a4, by rw [← c2]; exact a5, by rw [nw_self]; exact a6, by rw [← l1]; exact a7, by rw [← l1]; exact a3, fun j rl hj => ?_⟩
    obtain ⟨re, j1, e1, e2, -, e3, e4⟩ := l2 j rl hj
    obtain ⟨b1, b2⟩ := a8 j re j1
    have jl := (List.getElem?_eq_some_iff.1 j1).1
    obtain ⟨v1, -, -, v2, v3⟩ := wf rl (List.mem_of_getElem? hj)
    rw [rl_nat] at b1
    exact h.rule i (by omega) b1 b2 e1 e2 e3 e4 v1 v2 fun lvls pins e pin hp => by
      have := (v3 lvls pins e).2.2.1 pin hp; exact ⟨this.1, this.2.2.2⟩
  · dsimp only at ht
    rw [nE] at ht
    have t := ok.tbl c
    rw [ht] at t
    cases e1 : (ct c).tbl with
    | none => rw [e1] at t; exact t.elim
    | some v =>
      obtain ⟨tc, np, nf, nl⟩ := v
      rw [e1] at t
      obtain ⟨t1, t2, t3, t4⟩ := t
      obtain ⟨b1, b2, b3, b4, b5, b6, qq, b7, b8, -, b9⟩ := q.tbl _ _ _ _ e1
      obtain ⟨off, o1, o2, o3, o4⟩ := q.bod (by rw [e1]; exact fun z => nomatch z)
      obtain ⟨d1, d2⟩ := ok.bodies c t ht
      obtain ⟨-, w1, w2⟩ := ok.wf.table ht
      have tl := ok.tlps c t ht
      refine ⟨by rw [← t2]; exact b2, by rw [← t3]; exact b3, tc, qq, off, b4, b1, by rw [nE]; exact t1, by rw [← t2]; exact b5, by rw [← t3]; exact b6, b7, by rw [← tl]; exact hR.2.1 _ _ b8, by rw [← t3, ← b9]; exact o1, o2, by rw [← t3, ← b9]; exact o3, fun j hj => ?_⟩
      have jl : j < (ct c).bodies.length := by rw [b9, t3]; exact hj
      obtain ⟨z1, z2⟩ := o4 j _ (List.getElem?_eq_getElem jl)
      have jb : j < t.bodies.size := by rw [w1]; exact hj
      obtain ⟨v1, -, -, v2⟩ := w2 j _ (Array.getElem?_eq_getElem jb)
      have ed : t.bodies.getD j default = t.bodies[j] := by simp [Array.getD, jb]
      exact ⟨_, by rw [nw_self]; exact z1, by rw [ed]; exact h.pt i z2 (((d2 j _ (List.getElem?_eq_getElem jl)).2).trans ed) v1 v2⟩
  · have := (hR.2.1 _ _ q.lps.2).1; have := hR.1.n26; omega

/-! ## Cells, lists and masks -/

theorem ld64_eq' {C : Ctx} {m : W → W} {a w : W} (h : ld64 C m a = some w) : m a = w := by
  unfold ld64 at h
  split at h
  · exact Option.some.inj h
  · exact nomatch h

/-- A cell is as it was. -/
theorem Old.cell (i : Inv (pq C S m0 A0 env B D0) m g) {p : W} {c : Nat} (hp : 68719476784 ≤ p.toNat ∧ p.toNat < 68719477760) (h : Lit.Cell C m0 p c) : Lit.Cell C m p c :=
  ⟨by have e := i.old.same p (nwm (.inr (.inl hp))); unfold ld64; rw [e]; exact h.1, h.2⟩

/-- **The names with a cell of their own.** -/
theorem Old.prm (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) : ∀ x ∈ prms, ∃ c, m (nw x.1) = nw c ∧ c < 2 ^ 27 ∧ g.A.name c = x.2 := by
  have nE : g.A.name = A0.name := i.old.ext.name
  have f := h.cf
  have one : ∀ {p : Nat} {c : Nat} {N : Name}, 68719476784 ≤ p ∧ p < 68719477760 → Lit.Cell C m0 (nw p) c → A0.name c = N → ∃ c, m (nw p) = nw c ∧ c < 2 ^ 27 ∧ g.A.name c = N := fun {p c N} hp hc e => by
    have q := Old.cell i (by rw [nw64 (by omega)]; exact hp) hc
    exact ⟨c, ld64_eq' q.1, q.2, by rw [nE]; exact e⟩
  have ops : ∀ (j : Nat) N, opNs[j]? = some N → j < 14 → ∃ c, m (nw (68719477272 + 8 * j)) = nw c ∧ c < 2 ^ 27 ∧ g.A.name c = N := fun j N hj hl => by
    obtain ⟨c, c1, c2, -⟩ := f.ops j N hj
    refine one (by omega) ?_ c2
    have e : (68719477272 + nw j <<< (3 : Nat) : W) = nw (68719477272 + 8 * j) := by
      apply BitVec.eq_of_toNat_eq
      rw [nw64 (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, nw64 (by omega), Nat.shiftLeft_eq, show (68719477272 : W).toNat = 68719477272 from rfl]; omega
    rw [← e]; exact c1
  intro x hx
  simp only [prms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one (by decide) f.nat f.natN
  · exact one (by decide) f.zero.1 f.zero.2
  · exact one (by decide) f.succ.1 f.succ.2
  · exact ops 0 _ rfl (by decide)
  · exact ops 1 _ rfl (by decide)
  · exact ops 2 _ rfl (by decide)
  · exact ops 3 _ rfl (by decide)
  · exact ops 4 _ rfl (by decide)
  · exact ops 5 _ rfl (by decide)
  · exact ops 6 _ rfl (by decide)
  · exact ops 7 _ rfl (by decide)
  · exact ops 8 _ rfl (by decide)
  · exact ops 9 _ rfl (by decide)
  · exact ops 10 _ rfl (by decide)
  · exact ops 11 _ rfl (by decide)
  · exact ops 12 _ rfl (by decide)
  · exact ops 13 _ rfl (by decide)
  · exact one (by decide) f.tru.1 f.tru.2.1
  · exact one (by decide) f.fls.1 f.fls.2.1
  · exact one (by decide) f.str.1 f.str.2
  · exact one (by decide) f.byt.1 f.byt.2

/-- **A list of names in memory.** -/
theorem nmL_ln {A : Atoms} {q : Nat} {ps : List Name} (h : NmL C m A q ps) (hr : Reps C m A) : ∃ o, ld32 C m (91268055040 + nw q <<< (4 : Nat)) = some (nw o) ∧ ld32 C m (91268055040 + nw q <<< (4 : Nat) + 4) = some (nw ps.length) ∧ o + ps.length < 2 ^ 28 ∧
    ∀ k x, ps[k]? = some x → ∃ y, y < 2 ^ 28 ∧ A.name y = x ∧ ld32 C m (92341796864 + (nw o + nw k) <<< (2 : Nat)) = some (nw y) := by
  obtain ⟨r, P, hP, h26, L1, -⟩ := hr.ls
  obtain ⟨h1, h2⟩ := h
  have hrow := L1.rows q h1
  have hroom := L1.room q h1
  obtain ⟨e1, e2⟩ : ps = (r q).l.map A.name ∧ ∀ x ∈ (r q).l, x < 2 ^ 28 := by
    rcases h2 with ⟨rfl, rfl⟩ | ⟨-, k, g1, g2, -, g5, g4⟩
    · rw [L1.r0.2]; exact ⟨rfl, fun _ q => nomatch q⟩
    · obtain rfl : k = r q := g1.uniq hrow (by omega) g2 (by omega)
      exact ⟨g4, g5⟩
  have el : ps.length = (r q).l.length := by rw [e1, List.length_map]
  refine ⟨(r q).off, hrow.w0, by rw [el]; exact hrow.w4, by omega, fun k x hk => ?_⟩
  rw [e1, List.getElem?_map] at hk
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
  refine ⟨y, e2 y (List.mem_of_getElem? hy), rfl, ?_⟩
  rw [nw_add]; exact (hrow.el k y hy).1

/-- **The length of a list of levels in memory.** -/
theorem lvls_ln {A : Atoms} {l : Nat} (hr : Reps C m A) (h : l < A.nls) : ld32 C m (91268055040 + nw l <<< (4 : Nat) + 4) = some (nw (A.lvls l).length) ∧ (A.lvls l).length < 2 ^ 28 := by
  obtain ⟨r, P, hP, h26, L1, -⟩ := hr.ls
  have hrow := L1.rows l h
  have hroom := L1.room l h
  have el := Nf.LsDen.len (L1.den l h)
  rw [el]; exact ⟨hrow.w4, by omega⟩

/-- The rows of the permanent terms are as they were. -/
theorem Old.rowS (i : Inv (pq C S m0 A0 env B D0) m g) {n : Nat} (h : n < N1) (h0 : N0 < n) (h16 : n % 16 = 0) : m (nw n) = m0 (nw n) ∧ m (nw (n + 8)) = m0 (nw (n + 8)) := by
  have n1 : N1 = 4026531840 := rfl
  have n0 : N0 = 2147483648 := rfl
  exact ⟨i.old.same _ (nwm (.inr (.inr (.inr (by rw [nw64 (by omega)]; omega))))), i.old.same _ (nwm (.inr (.inr (.inr (by rw [nw64 (by omega)]; omega)))))⟩

theorem rw_uniq {m : W → W} {n a b c t fl rg a' b' c' t' fl' rg' : Nat} (h : Rw m n a b c t fl rg) (h' : Rw m n a' b' c' t' fl' rg') : a = a' ∧ b = b' ∧ c = c' ∧ t = t' := by
  have h1 := h.w1; have h2 := h.w2; have h3 := h'.w1; have h4 := h'.w2
  have := h.a; have := h.b; have := h.c; have := h.t; have := h.fl; have := h'.a; have := h'.b; have := h'.c; have := h'.t; have := h'.fl
  omega

/-- **A permanent term of now was one at the start.** -/
theorem Old.perm0 (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) : ∀ (n : Nat) (e : Expr), n < N1 → g.D n = some e → D0 n = some e := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro e hn hd
    have hb : N0 < n ∧ n < B := by
      have h1 := i.rows.hk; have h2 : N1 ≤ N3 := by decide
      rcases i.rows.rng n e hd with q | q | q
      · exact q
      · omega
      · omega
    suffices hh : D0 n ≠ none by
      obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 hh
      have := i.perm _ _ he
      rw [hd] at this; rw [he, this]
    rcases h.perm.all n hb.1 hb.2 (i.rows.al.1 n e hd) with q | ⟨a, b, c, t, fl, rg, w, q⟩
    · exact q
    exfalso
    obtain ⟨a', b', c', t', fl', rg', w', r, -⟩ := i.rows.row n e hd
    obtain ⟨s1, s2⟩ := Old.rowS i hn hb.1 (i.rows.al.1 n e hd)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rw_uniq (w.congr s1 s2) w'
    have no : ∀ {k : Nat} {E : Expr}, g.D k = some E → k < n → D0 k ≠ none := fun h1 h2 h3 => by
      rw [ih _ h2 _ (by omega) h1] at h3; exact nomatch h3
    unfold Nrd at q
    cases r with
    | app d1 d2 _ o1 o2 _ | lam d1 d2 o1 o2 | pi d1 d2 o1 o2 =>
      rcases q with q | ⟨-, -, ⟨-, q⟩ | ⟨-, q⟩⟩ | ⟨q, -⟩ | ⟨q, -⟩
      · exact absurd q (by decide)
      · exact no d1 o1 q
      · exact no d2 o2 q
      · exact absurd q (by decide)
      · exact absurd q (by decide)
    | letE d1 d2 d3 o1 o2 o3 =>
      rcases q with q | ⟨-, -, ⟨-, q⟩ | ⟨-, q⟩⟩ | ⟨-, -, q⟩ | ⟨q, -⟩
      · exact absurd q (by decide)
      · exact no d1 o1 q
      · exact no d2 o2 q
      · exact no d3 o3 q
      · exact absurd q (by decide)
    | proj _ d1 o1 =>
      rcases q with q | ⟨-, q, -⟩ | ⟨q, -⟩ | ⟨-, -, q⟩
      · exact absurd q (by decide)
      · exact absurd q (by decide)
      · exact absurd q (by decide)
      · exact no d1 o1 q
    | _ => omega

/-- **The first bit of a mask.** -/
theorem Old.m1 (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) {n : Nat} {t : Expr} (hn : n < N1) (hd : g.D n = some t) : ∃ w, ld32 C m (nw n >>> (2 : Nat) + 536870912) = some w ∧ (w &&& 1 = 0 → t.hasLooseBVarB 0 = false) := by
  have d0 := h.perm0 i n t hn hd
  have hb := h.perm.rng n t d0
  obtain ⟨M, F, ⟨-, -, w, w1, w2⟩, hM⟩ := h.mask n t d0
  have n1 : N1 = 4026531840 := rfl
  have n0 : N0 = 2147483648 := rfl
  have h16 := (h.perm.al.1 n t d0)
  have ea : (nw n >>> (2 : Nat) + 536870912 : W).toNat = n / 4 + 536870912 := by rw [(node_addr (by rw [nw64 (by omega)]; omega)).1, nw64 (by omega)]
  refine ⟨w, (Memo.ld32_congr (by omega) (i.old.same _ (nwm (.inr (.inr (.inl (by rw [align8_toNat]; omega))))))).trans w1, fun h0 => ?_⟩
  have key : (Nd.ow M).keep 0 = false → t.hasLooseBVarB 0 = false := fun h => by
    rw [Expr.hasLooseBVarB_eq]
    cases e : t.hasLooseBVar 0 with
    | false => rfl
    | true => have : (NM.nmaskF t).1.keep 0 = true := NM.nmask_sound t 0 e; rw [← hM.1, h] at this; exact nomatch this
  rcases w2 with ⟨-, rfl⟩ | ⟨-, k, hk, rfl, -⟩
  · exact key (bit0.1 h0)
  · have : k < 2 ^ 28 := by have := h.wm; unfold WmN at this; omega
    have := (Nd.wide_rd this M).2.2.2.2.1 h0
    exact key (bit0.1 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact this)))

/-! ## Tests of the tables, and division -/

theorem Old.ctRow (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) {c : Nat} (hc : c < 2 ^ 27) : CtRow C m c (ct c) := by
  obtain ⟨w, w1, q⟩ := h.now i c hc
  obtain ⟨fl, f1, f2, -⟩ := q.flags
  refine ⟨w, w1, q.kind.1, q.kind.2, q.arity.1, q.arity.2, ⟨fl, f1, f2⟩, fun tc np nf nl e => ?_⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, p, t7, t8, rfl, -⟩ := q.tbl tc np nf nl e
  obtain ⟨_, -, l2, l3, -⟩ := nmL_ln (i.old.rep.2.1 p _ t8) i.old.rep.1
  exact ⟨t1, t2, t3, by omega, t4, t5, t6, nw p, t7, l2⟩

/-- A table without parameters. -/
theorem Old.tbIs (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) {c d n : Nat} (x : tblIs (ct c) d n = true) : ∃ t, env.findTable? (A0.name c) = some t ∧ t.ctor = A0.name d ∧ t.numParams = 0 ∧ t.numFields = n ∧ t.levelParams = [] := by
  have x := of_decide_eq_true x
  have ht := h.ok.tbl c
  rw [x] at ht
  cases e4 : env.findTable? (A0.name c) with
  | none => rw [e4] at ht; exact ht.elim
  | some t =>
    rw [e4] at ht
    obtain ⟨t1, t2, t3, t4⟩ := ht
    exact ⟨t, rfl, t1.symm, t2.symm, t3.symm, List.eq_nil_of_length_eq_zero t4.symm⟩

theorem Old.strT (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) {c d : Nat} (e1 : A0.name c = stringName) (e2 : A0.name d = stringOfByteArrayName) (x : tblIs (ct c) d 2 = true) : strTableOk env = true := by
  obtain ⟨t, t0, t1, t2, t3, t4⟩ := h.tbIs x
  rw [e1] at t0; rw [e2] at t1
  unfold strTableOk Env.findProj?
  rw [t0]; simp only [t3]
  rw [ite_eq_left (by decide)]
  simp only [ProjTable.entry, t1, t2, t3, t4, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

theorem Old.bytT (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) {c d : Nat} (e1 : A0.name c = byteArrayName) (e2 : A0.name d = byteArrayMkName) (x : tblIs (ct c) d 1 = true) : byteTableOk env = true := by
  obtain ⟨t, t0, t1, t2, t3, t4⟩ := h.tbIs x
  rw [e1] at t0; rw [e2] at t1
  unfold byteTableOk Env.findProj?
  rw [t0]; simp only [t3]
  rw [ite_eq_left (by decide)]
  simp only [ProjTable.entry, t1, t2, t3, t4, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

/-- A cell of a literal's name. -/
theorem Old.lcell (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) (i : Inv (pq C S m0 A0 env B D0) m g) {p : W} {N : Name} (hp : (p, N) ∈ litCells) (h1 : 68719476784 ≤ p.toNat ∧ p.toNat < 68719477760) (h8 : p.toNat % 8 = 0) : ∃ c, Lit.Cell C m p c ∧ A0.name c = N := by
  obtain ⟨c, c1, -, c2, c3⟩ := h.lits.cell p N hp
  exact ⟨c, Old.cell i h1 ⟨by unfold ld64; rw [ite_eq_left (h.hA _ h8 (by omega) (by omega)), c1], c2⟩, c3⟩

/-- Nothing happened. -/
theorem nx_same {s s' : St σ} {Q : Gs → W → Prop} {w : W} (i : Inv (pq C S m0 A0 env B D0) s.mem g) (e : s' = s) (hQ : Q g w) : Nx (pq C S m0 A0 env B D0) s g Q w s' := by
  subst e; exact ⟨g, i, Stq.refl _ _, .refl _, hQ⟩

/-- **What the core asks of the old program about constants.** -/
theorem cts (h : Old C S Lp Rl nn I ns ct cfg φ0 m0 A0 env B D0) : Cts σ (pq C S m0 A0 env B D0) where
  wf := h.ok.wf
  row := ⟨fun c => (Rl c).toNat, fun m g i c hc => (h.row i hc).imp fun _ q => q.1⟩
  lp := ⟨Lp, fun m g i c w r ci hc hci hw => by
    obtain ⟨w', q, q'⟩ := h.row i hc
    obtain rfl : w' = w := (nw_iff (by have := q.lt; omega) (by have := hw.lt; omega)).1 (Option.some.inj (q.ix.symm.trans hw.ix))
    have nE : g.A.name = A0.name := i.old.ext.name
    refine q' ?_
    dsimp only at hci
    rw [h.ok.kind c, ← nE, hci]; cases ci <;> simp [kindOf]⟩
  inj := fun m g i a b _ _ e => by
    have nE : g.A.name = A0.name := i.old.ext.name
    rw [nE] at e; exact h.inj.name _ _ e
  ln := fun m g i q ps hq => nmL_ln hq i.old.rep.1
  ll := fun m g i l hl => lvls_ln i.old.rep.1 hl
  pr := fun m g i => h.prm i
  lit := fun m g i => by
    have e : ∀ k : Nat, 68719476784 ≤ k ∧ k < 68719477760 → m (nw k) = m0 (nw k) := fun k hk => i.old.same _ (nwm (.inr (.inl (by rw [nw64 (by omega)]; exact hk))))
    rw [e _ (by decide), e _ (by decide), e _ (by decide)]
    exact ⟨h.lits.fN.1, h.lits.fB.1, h.lits.fS.1⟩
  m1 := fun m g i n e hn hd => h.m1 i hn hd
  nb := fun X s g hY i hφ => by
    have t := Old.cell i (by decide) h.cf.tru.1
    have f := Old.cell i (by decide) h.cf.fls.1
    obtain ⟨w, w1, w2, -⟩ := h.ctRow i t.2
    obtain ⟨v, v1, v2, -⟩ := h.ctRow i f.2
    have sm : ∀ {c : Nat} {n : Name}, A0.name c = n → nw (ct c).kind ≠ 0 → (env.find? n).isSome = true := fun {c n} e q => by
      obtain ⟨ci, e'⟩ := kind_none (o := env.find? (A0.name c)) fun c0 => q (by rw [h.ok.kind c, c0]; rfl)
      rw [← e, e']; rfl
    have ok : Nx (pq C S m0 A0 env B D0) s g (fun _ w => w ≠ 0 → (env.find? boolTrueName).isSome = true ∧ (env.find? boolFalseName).isSome = true) 0 s := nx_same i rfl fun c => absurd rfl c
    dsimp only [Nm.l_nat_bool_ok, Nm.s_nat_bool_ok]
    refine wp_ev t.1 (wp_ite (fun _ => wp_pure ok) fun _ => wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ok) fun q1 => ?_)))
    exact wp_ev f.1 (wp_ite (fun _ => wp_pure ok) fun _ => wp_ev v1 (wp_ev v2 (wp_ite (fun _ => wp_pure ok) fun q2 => wp_pure (nx_same i rfl fun _ => ⟨sm h.cf.tru.2.1 q1, sm h.cf.fls.2.1 q2⟩))))
  st := fun X s g hY i hφ => by
    obtain ⟨c, c1, c2⟩ := h.lcell i (p := 68719477400) (N := stringName) (by simp [litCells]) (by decide) (by decide)
    obtain ⟨d, d1, d2⟩ := h.lcell i (p := 68719477408) (N := stringOfByteArrayName) (by simp [litCells]) (by decide) (by decide)
    show wp (Nm.l_str_table_ok C) _ _ _
    rw [str_tblB]
    refine (tblB_wp (n := 2) c1 d1 (h.ctRow i c1.2) (by decide)).imp ?_ fun _ _ _ x => x
    rintro x _ ⟨rfl, y⟩
    exact nx_same i rfl fun x0 => h.strT c2 d2 ((Bool.not_eq_false _).mp fun q => x0 (y.2 q))
  bt := fun X s g hY i hφ => by
    obtain ⟨c, c1, c2⟩ := h.lcell i (p := 68719477424) (N := byteArrayName) (by simp [litCells]) (by decide) (by decide)
    obtain ⟨d, d1, d2⟩ := h.lcell i (p := 68719477432) (N := byteArrayMkName) (by simp [litCells]) (by decide) (by decide)
    show wp (Nm.l_byte_table_ok C) _ _ _
    rw [byte_tblB]
    refine (tblB_wp (n := 1) c1 d1 (h.ctRow i c1.2) (by decide)).imp ?_ fun _ _ _ x => x
    rintro x _ ⟨rfl, y⟩
    exact nx_same i rfl fun x0 => h.bytT c2 d2 ((Bool.not_eq_false _).mp fun q => x0 (y.2 q))
  dm := fun X s g x y hY i hx hy hy2 => by
    refine (Lit.nat_divmod_wp h.hA.domL.reg hx hy hy2).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨rfl, h2, h3, -, h5⟩
    have rn : (149253259296 : W).toNat = 149253259296 := rfl
    have a1 : ∀ q : W, LvA q → s'.mem q = s.mem q := fun q hq => h5 q fun c => by have := hq.num; rw [c, rn] at this; omega
    have a2 : ∀ q : W, LeqOwn q → s'.mem q = s.mem q := fun q hq => h5 q fun c => by have := hq.num; rw [c, rn] at this; omega
    have a3 : ∀ k, OwnK k ∨ (2147483648 ≤ k ∧ k < 4026531840) → s'.mem (nw k) = s.mem (nw k) := fun k hk => h5 _ fun c => by
      have := congrArg BitVec.toNat c
      rw [nw64 (by unfold OwnK at hk; omega), rn] at this; unfold OwnK at hk; omega
    have L : Lvs C S m0 A0 s'.mem g.A := ⟨i.old.ext, ⟨i.old.rep.1.frame h.hA.domL a1, fun p ps q => (i.old.rep.2.1 p ps q).frame i.old.rep.1.n26 (.refl _) fun q hq => a1 q (.inr (.inl hq.ls)),
      litRep_rem h.hA.domL.reg i.old.rep.2.2 rfl rfl fun q _ hq => h5 q hq⟩, i.old.leq.frame h.hA.domL (.refl _) a2, fun q hq => (h5 q fun c => hq (.inr (.inr (.inr c)))).trans (i.old.same q hq), i.old.inj⟩
    exact ⟨rfl, h3, i.lev (A' := g.A) (Dm.of h.hA) (.refl _) L fun k hk _ => a3 k hk, stq_lev i (.refl _) fun k hk => a3 k (.inl hk), h2⟩
end
end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.cts
