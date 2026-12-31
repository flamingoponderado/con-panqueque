import ConPanqueque.Lift.Trial.RowIns
import ConPanqueque.Lift.Trial.QrInst
import ConPanqueque.Lift.Trial.BkTb

/-!
# Trial: one constant of a block is stored

**`InsM.inst`**: after `fe_inst` and the words of the constant's kind, the installation's memory has one row more.
**`cx_put_wp`**: `ind_cx_put` puts words at the end of the pool.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt EnvLe absN CtOK CtOK' typeLeaf2 peelN sortOf)

variable {σ : Type}

section
variable {C : Ctx} {S0 S : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 m m1 m' : W → W} {Lp : Nat → Nat} {Rl : Nat → W} {a a' : Atoms} {ct : CTab} {pb rb pb' rb' : Nat}

/-- **One constant more.** -/
theorem InsM.inst (hA : DomAll C) (h : InsM C S0 I nn fs m0 m S Lp Rl a ct pb rb) (hwf : fs.WF) (hsz : fs.nodes.size = nn) {c i pl k n tn : Nat} {fl r kw : W} {xs : List Nat} {E : NM.L2.CEnt} (hcn : c < 2 ^ 27) (hnew : (fs.ct c).kind = 0)
    (hq : InstQ C S { fs with atoms := a } I m c kw fl 0 tn xs i pl k n a' m1)
    (o0 : ∀ q, ¬ InsW q → m' q = m1 q) (o1 : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 98784247808 → ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → m' q = m1 q)
    (ox : ∀ q : W, (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) ∨ q.toNat = 68719476848 → m' q = m1 q)
    (o2 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C m' b = ld32 C m1 b)
    (o3 : ∀ q : W, 104152956928 ≤ q.toNat → q.toNat < 104152956928 + 32 * rb → m' q = m1 q)
    (w32 : ∀ k : W, k.toNat < 28 → k.toNat % 4 = 0 → ld32 C m' (rowA i + k) = ld32 C m1 (rowA i + k)) (w8 : ∀ k : W, k.toNat < 3 → ld8 C m' (rowA i + k) = ld8 C m1 (rowA i + k))
    (hkw : kw = nw E.kind) (hk1 : E.kind < 256) (hk0 : E.kind ≠ 0) (hk2 : E.kind ≠ 2) (e2 : E.lps = xs.map a.name) (e3 : E.nlps = xs.length) (e4 : E.ty = tn) (e5 : E.arity = k) (e6 : E.res = sortOf fs n) (e7 : E.tbl = none)
    (f1 : fl &&& 16 = 0) (f2 : fl &&& 8 = 0 ↔ E.isk = false) (hK : KdW C m' I nn fs.atoms i fl r E) (hlen : xs.length < 2 ^ 28) (ht : tn < nn) (_ : nn ≤ 2 ^ 32)
    (hP : RowPl C m' r (nw i) E pb') (hpb : pb ≤ pb') (hpl' : pb' ≤ 2 ^ 28) (hcx : ld64 C m' 68719476816 = some (nw pb'))
    (hrb : rb ≤ rb') (hrl' : rb' ≤ 2 ^ 25) (hrn : ld64 C m' 68719476824 = some (nw rb')) (hE6 : E.kind = 6 → r.toNat + E.rules.length ≤ rb') (F : W → W) :
    InsM C S0 I nn fs m0 m' (S.add pl (xs.map a.name) F) (updN Lp c pl) (updN Rl c r) a' (updN ct c E) pb' rb' := by
  have iB := hq.lt
  have r0 := rowA_nat iB
  have hD := hA.domL
  have hR := hq.row
  have k0 := w8 0 (by decide)
  rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at k0
  have hrepF := hq.rep F
  have hmo : MoreLs a a' := hq.more
  have at1 : ∀ q, AtA q → m' q = m1 q := fun q hq => o0 q (by have := hq.imp LvA.num LtA.num; unfold InsW; omega)
  have hsort : ∀ rs, sortOf fs n = some rs → rs < fs.atoms.nl := fun rs e' => by
    unfold NM.L2.sortOf NM.L2.nodeRow at e'
    cases z : fs.nodes[n]? with
    | none => rw [z] at e'; exact nomatch e'
    | some x =>
      rw [z] at e'
      cases z' : x.row with
      | sort u =>
        simp only [Option.map_some, z'] at e'
        obtain rfl := Option.some.inj e'
        have := hwf.nodes.atoms n x z; rw [z'] at this; exact this
      | _ => simp only [Option.map_some, z'] at e'; exact nomatch e'
  have hnl : a'.nl ≤ 2 ^ 28 := hrepF.1.nl.1
  have hnl2 : fs.atoms.nl ≤ a'.nl := (h.more.trans hmo).ext.nl
  have hnls : fs.atoms.nls ≤ a'.nls := (h.more.trans hmo).ext.nls
  have hrs : ld32 C m1 (rowA i + 24) = some (rsW (sortOf fs n)) := hR.rs
  have res0 : E.res = none → ld32 C m' (rowA i + 24) = some 4294967295 := fun e => by rw [w32 24 (by decide) (by decide), hrs, ← e6, e]; rfl
  have res1 : ∀ rs, E.res = some rs → ld32 C m' (rowA i + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < a'.nl := fun rs e => by
    have := hsort rs (e6.symm.trans e)
    exact ⟨by rw [w32 24 (by decide) (by decide), hrs, ← e6, e]; rfl, by omega, by omega⟩
  have tyw : ld32 C m' (rowA i + 4) = some (I.N E.ty) := by rw [w32 4 (by decide) (by decide), e4]; exact hR.ty
  have flw : ld8 C m' (rowA i + 1) = some fl := (w8 1 (by decide)).trans hR.fl
  have hpk : PiEnd fs tn k n := ⟨by rw [← peelN_nodes (s := fs) (t := { fs with atoms := a }) rfl]; exact hq.pi.peel, hq.pi.stop, hq.pi.le⟩
  have hrw : CtW C (topP (S.add pl (xs.map a.name) F)) m' I nn a' pl r (nw i) E := {
    pool := hP.mono hpl'
    lt := by rw [nw_toNat (by omega)]; exact iB
    kind := ⟨by rw [← hkw]; exact k0.trans hR.kd, hk1⟩
    flags := ⟨fl, flw, ⟨fun _ => e7, fun _ => f1⟩, f2⟩
    arity := ⟨by rw [e5]; exact (w32 20 (by decide) (by decide)).trans hR.ar, by rw [e5]; have := hpk.le; omega⟩
    nlps := ⟨by rw [e3]; exact (w32 16 (by decide) (by decide)).trans hR.np, by rw [e3]; omega⟩
    lps := ⟨(w32 12 (by decide) (by decide)).trans hR.ls, by rw [e2]; exact .inr ⟨rfl, rfl⟩⟩
    tbl := fun _ _ _ _ e => nomatch e7.symm.trans e
    val := fun e => absurd e hk2
    ctor := fun e => let ⟨a1, _, a3, a4, _, a6⟩ := hK.ctor e; ⟨a1, a3, a4, a6, tyw, by rw [e4]; exact ht⟩
    ind := fun e => let ⟨a1, a2, a3, a4, a5, _⟩ := hK.ind e; ⟨⟨fl, flw, a1, a2⟩, res0, res1, tyw, by rw [e4]; exact ht, a3, a4, a5⟩
    gen := fun _ => ⟨res0, res1, tyw, by rw [e4]; exact ht⟩
    bod := fun e => absurd e7 e
    recu := fun e => let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hK.recu e; ⟨a1, a2, a3, a4, a5, a6, a7, fun j re hj => ⟨(a8 j re hj).1, fun z => Nat.lt_of_lt_of_le ((a8 j re hj).2 z) hnls⟩⟩
    ctnf := fun e => let ⟨_, a2, _, _, a5, _⟩ := hK.ctor e; ⟨a2, a5⟩
    dfn := fun e => absurd e hk2
    cts := fun e => (hK.ind e).2.2.2.2.2 }
  have cx : ∀ {c'}, c' < 2 ^ 27 → ld32 C m' (cxC c') = ld32 C m1 (cxC c') := fun {c'} h' => by
    have := cxC_nat h'; have := align8_toNat (cxC c')
    exact ld32_congr (by omega) (ox _ (.inl (by omega)))
  have ll : ∀ {q : W}, LlOwn q → (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
      (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) := fun x => (show LvA _ from .inr (.inl x.ls)).num
  have o9 : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 105226698752 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 32) → m1 q = m q := fun q q1 q2 q3 q4 =>
    hq.out q (by omega) (by omega) q3 (fun x => by have := ll x; omega) q4
  refine h.put hD hcn hnew hmo (RepsN.same hD hrepF at1) rfl (fun _ _ x => .inl x) hq.pos iB ((cx hcn).trans hq.own) (fun c' h' hne => ⟨(cx h').trans (hq.oth c' h' hne).1, (hq.oth c' h' hne).2⟩) (fun q q1 q2 => ?_) (fun q q1 q2 q3 => ?_)
    (fun b b1 b2 b3 => ?_) (fun q q1 q2 => ?_) (hq.cin.keep (ox _ (.inr rfl)) fun q q1 q2 => ox q (.inl ⟨q1, q2⟩)) hrw (by have := hq.pl26; omega) hk0 hP ((w8 2 (by decide)).trans hR.cl) (fun j hj => ?_) hpb hpl' hcx hrb hrl' hrn hE6
  · refine (o0 q q1).trans (hq.out q ?_ ?_ ?_ q2 ?_) <;> (unfold InsW at q1; omega)
  · exact (o1 q q1 q2 q3).trans (o9 q q1 (by omega) (by omega) (by omega))
  · have := h.pbl; have := align8_toNat b
    exact (o2 b b1 b2 b3).trans (ld32_congr b1 (o9 _ (by omega) (by omega) (by omega) (by omega)))
  · have := h.rbl
    exact (o3 q q1 q2).trans (o9 _ (by omega) (by omega) (by omega) (by omega))
  · rw [e5] at hj; rw [e4]; exact peelN_le hpk.peel hj

theorem nwPl1 (a : Nat) : nw a + 1 = nw (a + 1) := nwA a 1

/-! ### Words at the end of the pool -/

theorem plA {j : Nat} (h : j < 2 ^ 28) : (103079215104 + nw j <<< (2 : Nat) : W).toNat = 103079215104 + 4 * j := by
  have e : (103079215104 : W).toNat = 103079215104 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega

/-- **The words `vs` stand in the pool from `pb` on**; what was below is there. -/
structure PoolW (C : Ctx) (m m' : W → W) (pb : Nat) (vs : List W) : Prop where
  out : ∀ q : W, ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 104152956928) → m' q = m q
  low : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C m' b = ld32 C m b
  rd : ∀ (j : Nat) v, vs[j]? = some v → ld32 C m' (103079215104 + nw (pb + j) <<< (2 : Nat)) = some v

theorem PoolW.nil : PoolW C m m pb [] := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun j v h => by simp at h⟩

theorem PoolW.snoc (hA : DomAll C) {vs : List W} (h : PoolW C m m1 pb vs) {v : W} (hv : v.toNat < 2 ^ 32) (hr : pb + vs.length < 2 ^ 28) :
    ∃ m2, ConPanqueque.Lift.st32 C m1 (103079215104 + nw (pb + vs.length) <<< (2 : Nat)) v = some m2 ∧ PoolW C m m2 pb (vs ++ [v]) := by
  have e := plA hr
  have al := align8_toNat (103079215104 + nw (pb + vs.length) <<< (2 : Nat))
  obtain ⟨m2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := m1) (a := 103079215104 + nw (pb + vs.length) <<< (2 : Nat)) v (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m2, v1, fun q hq => (v4 q (ne_of_toNat (by omega))).trans (h.out q hq), fun b b1 b2 b3 => (v3 b b1 (ne_of_toNat (by omega))).trans (h.low b b1 b2 b3), fun j x hj => ?_⟩
  rcases Nat.lt_or_ge j vs.length with c | c
  · rw [List.getElem?_append_left c] at hj
    have e' := plA (j := pb + j) (by omega)
    exact (v3 _ (by omega) (ne_of_toNat (by omega))).trans (h.rd j x hj)
  · have hj' := (List.getElem?_eq_some_iff.1 hj).1
    rw [List.length_append, List.length_singleton] at hj'
    obtain rfl : j = vs.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    obtain rfl : v = x := Option.some.inj hj
    rw [v2, Nd.lo32_of hv]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {pb : Nat}

/-- **`ind_cx_put`**: the words at `p` are put at the end of the pool; the answer is where. -/
theorem cx_put_wp (hA : DomAll C) (hE : ∀ s, X (nm [69, 114, 114]) 11 s) {p : W} {ws : List W} (hp : ∀ (j : Nat) v, ws[j]? = some v → ld32 C s.mem (p + nw j <<< (2 : Nat)) = some v)
    (hsep : ∀ j, j < ws.length → (p + nw j <<< (2 : Nat)).toNat % 4 = 0 ∧ ¬ (103079215104 ≤ (p + nw j <<< (2 : Nat)).toNat ∧ (p + nw j <<< (2 : Nat)).toNat < 104152956928))
    (hc : ld64 C s.mem 68719476816 = some (nw pb)) (hpb : pb ≤ 2 ^ 28) (hl : ws.length < 2 ^ 31) :
    wp (Nm.l_ind_cx_put C p (nw ws.length)) (fun w s' => w = nw pb ∧ pb + ws.length < 2 ^ 28 ∧ s'.ffi = s.ffi ∧ ∃ m1, PoolW C s.mem m1 pb ws ∧ s'.mem = upd1 m1 68719476816 (nw (pb + ws.length))) X s := by
  show wp (Nm.s_ind_cx_put C _ _).1 _ _ _
  dsimp only [Nm.s_ind_cx_put]
  refine wp_ev (a := nw pb) hc (wp_ite (fun _ => wp_throw (hE _)) fun hr => wp_retS ?_)
  rw [nwA] at hr
  have hr : pb + ws.length < 2 ^ 28 := by
    refine Nat.lt_of_not_le fun q => hr ?_
    rw [BitVec.le_def, nw_toNat (by omega)]; exact q
  refine wp_seqI (fun vs s' => vs = [nw ws.length, nw pb, p, nw ws.length] ∧ s'.ffi = s.ffi ∧ PoolW C s.mem s'.mem pb ws) ?_ ?_
  · refine wp_while (fun vs s' => ∃ j, j ≤ ws.length ∧ vs = [nw j, nw pb, p, nw ws.length] ∧ s'.ffi = s.ffi ∧ PoolW C s.mem s'.mem pb (ws.take j)) ?_ ⟨0, Nat.zero_le _, rfl, rfl, .nil⟩
    rintro vs s1 ⟨j, hj, rfl, f1, hw⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ j < ws.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      obtain rfl : j = ws.length := by omega
      rw [List.take_length] at hw
      exact ⟨rfl, f1, hw⟩
    · have jl : j < ws.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
      have hg : ws[j]? = some ws[j] := List.getElem?_eq_getElem jl
      obtain ⟨z1, z2⟩ := hsep j jl
      have al := align8_toNat (p + nw j <<< (2 : Nat))
      have rd : ld32 C s1.mem (p + nw j <<< (2 : Nat)) = some ws[j] := (ld32_congr z1 (hw.out _ (by omega))).trans (hp j _ hg)
      have hv : ws[j].toNat < 2 ^ 32 := Nd.ld32_lt z1 rd
      have tl : (ws.take j).length = j := by rw [List.length_take]; omega
      obtain ⟨m2, u1, u2⟩ := hw.snoc hA (v := ws[j]) hv (by omega)
      rw [tl] at u1
      refine wp_ev (a := ws[j]) rd (wp_upd (m := m2) (by rw [nwA]; exact u1) (wp_pure ⟨j + 1, jl, ?_, f1, ?_⟩))
      · simp only [List.set_cons_zero]; rw [nwPl1]
      · rw [List.take_succ_eq_append_getElem jl]; exact u2
  · rintro _ s1 ⟨rfl, f1, hw⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [nwA]
    refine wp_upd (m := upd1 s1.mem 68719476816 (nw (pb + ws.length))) (st64_dom (hA _ (by decide) (by decide) (by decide))) (wp_pure ⟨rfl, hr, f1, s1.mem, hw, rfl⟩)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.InsM.inst
#print axioms ConPanqueque.Lift.Front.cx_put_wp
