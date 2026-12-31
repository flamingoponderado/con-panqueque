import ConPanqueque.Lift.Trial.FeInst

/-!
# Trial: the table of constants after a constant is installed

**`EPre.installed`**: after `fe_inst` and the store of the rank, the engine's invariant holds at the table with the new constant.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ld32_congr align8_toNat addK lo32_small ne_of_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State Atoms CTab LitCfg LvlCmp RuleEnt peelN sortOf nodeRow NEnt typeLeaf2)

variable {σ : Type}

/-- **A row stays** when its words do and the pool as far as it uses it; the store of the name lists may have grown. -/
theorem CtW.keepP {C : Ctx} {S S' : SPar} {nn p : Nat} {rl w : W} {m m' : W → W} {I : IdMap} {a a' : Atoms} {e : NM.L2.CEnt} {pb : Nat} (q : CtW C S m I nn a p rl w e) (hP : RowPl C m rl w e pb) (hb : poolE S ≤ poolE S') (hS : ∀ p ps, S p ps → S' p ps) (ha : a.Ext a')
    (er : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k))
    (eb : ∀ k : W, k.toNat < 2 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k))
    (e32 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C m' b = ld32 C m b)
    (eu : e.kind = 6 → ∀ (j : Nat) (k : W), j < e.rules.length → (rl + BitVec.ofNat 64 j).toNat < 2 ^ 25 → k.toNat < 32 → k.toNat % 4 = 0 →
      ld32 C m' (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + k) = ld32 C m (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + k))
    (e64 : ld64 C m' (94489280512 + w <<< (7 : Nat) + 56) = ld64 C m (94489280512 + w <<< (7 : Nat) + 56)) : CtW C S' m' I nn a' p rl w e := by
  have hw := q.lt
  have r32 : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k) := er
  have r8 : ∀ k : W, k.toNat < 2 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k) := eb
  have r0 := r8 0 (by decide)
  rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at r0
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [r32 40 (by decide) (by decide) (by decide)]; exact q.ctnf, by rw [e64, r8 1 (by decide)]; exact q.dfn, ?_,
    (q.pool.mono hb).keep (Nat.le_refl _) er fun hk j hj => eu hk j 20 hj (by have := (q.recu hk).2.2.1; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide) (by decide)⟩
  · rw [r0]; exact q.kind
  · rw [r8 1 (by decide)]; exact q.flags
  · rw [r32 20 (by decide) (by decide) (by decide)]; exact q.arity
  · rw [r32 16 (by decide) (by decide) (by decide)]; exact q.nlps
  · rw [r32 12 (by decide) (by decide) (by decide)]; exact ⟨q.lps.1, hS _ _ q.lps.2⟩
  · rw [r32 80 (by decide) (by decide) (by decide), r32 84 (by decide) (by decide) (by decide), r32 88 (by decide) (by decide) (by decide), r32 92 (by decide) (by decide) (by decide)]; exact fun tc np nf nl z => let ⟨a1, a2, a3, a4, a5, a6, x, a7, a8, a9⟩ := q.tbl tc np nf nl z; ⟨a1, a2, a3, a4, a5, a6, x, a7, hS _ _ a8, a9⟩
  · rw [r32 8 (by decide) (by decide) (by decide)]; exact q.val
  · rw [r32 36 (by decide) (by decide) (by decide), r32 44 (by decide) (by decide) (by decide), r32 4 (by decide) (by decide) (by decide)]; exact q.ctor
  · rw [r8 1 (by decide), r32 24 (by decide) (by decide) (by decide), r32 4 (by decide) (by decide) (by decide), r32 28 (by decide) (by decide) (by decide), r32 32 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨t1, t2, t3, t4⟩ := q.ind hk
    exact ⟨t1, t2, fun rs z => ⟨(t3 rs z).1, (t3 rs z).2.1, Nat.lt_of_lt_of_le (t3 rs z).2.2 ha.nl⟩, t4⟩
  · rw [r32 24 (by decide) (by decide) (by decide), r32 4 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨t2, t3, t4⟩ := q.gen hk
    exact ⟨t2, fun rs z => ⟨(t3 rs z).1, (t3 rs z).2.1, Nat.lt_of_lt_of_le (t3 rs z).2.2 ha.nl⟩, t4⟩
  · rw [r32 96 (by decide) (by decide) (by decide), r32 100 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨off, o1, o2, o3, o4⟩ := q.bod hk
    have hpb := hP.bod hk off o2 (by omega)
    refine ⟨off, o1, o2, o3, fun k bn hb => ?_⟩
    have hkl := (List.getElem?_eq_some_iff.mp hb).1
    have ea : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
      have e : (103079215104 : W).toNat = 103079215104 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
    rw [e32 _ (by omega) (by omega) (by omega)]; exact o4 k bn hb
  · rw [r32 48 (by decide) (by decide) (by decide), r32 52 (by decide) (by decide) (by decide), r32 72 (by decide) (by decide) (by decide), r32 76 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := q.recu hk
    refine ⟨t1, t2, t3, t4, t5, t6, t7, fun j re hj => ?_⟩
    obtain ⟨u, v⟩ := t8 j re hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have hr : (rl + BitVec.ofNat 64 j).toNat < 2 ^ 25 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have eu := fun k => eu hk j k hj' hr
    have hpn := hP.pins hk j re hj
    generalize rl + BitVec.ofNat 64 j = r at u hr eu hpn
    have q32 : ∀ k : W, k.toNat < 32 → k.toNat % 4 = 0 → ld32 C m' (104152956928 + r <<< (5 : Nat) + k) = ld32 C m (104152956928 + r <<< (5 : Nat) + k) := fun k k1 k2 =>
      eu k k1 k2
    have q0 := q32 0 (by decide) (by decide)
    rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at q0
    have pins : re.fire = 1 → ∃ off, ld32 C m' (104152956928 + r <<< (5 : Nat) + 20) = some (nw off) ∧ ld32 C m' (104152956928 + r <<< (5 : Nat) + 24) = some (nw re.pins.length) ∧
        off + re.pins.length < 2 ^ 28 ∧ ∀ (k : Nat) pn, re.pins[k]? = some pn → ld32 C m' (103079215104 + nw (off + k) <<< (2 : Nat)) = some (I.N pn) ∧ pn < nn := fun z => by
      obtain ⟨off, o1, o2, o3, o4⟩ := u.pins z
      have hpb := hpn z off o1 (by omega)
      refine ⟨off, (q32 20 (by decide) (by decide)).trans o1, (q32 24 (by decide) (by decide)).trans o2, o3, fun k pn hk => ?_⟩
      obtain ⟨o5, o6⟩ := o4 k pn hk
      have hkl := (List.getElem?_eq_some_iff.mp hk).1
      have ea : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
        have e : (103079215104 : W).toNat = 103079215104 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
      exact ⟨by rw [e32 _ (by omega) (by omega) (by omega)]; exact o5, o6⟩
    exact ⟨⟨q0.trans u.ctor, (q32 4 (by decide) (by decide)).trans u.nf, by exact (q32 8 (by decide) (by decide)).trans u.body,
      (q32 12 (by decide) (by decide)).trans u.fire, (q32 16 (by decide) (by decide)).trans u.lvls, u.ctorLt, u.nfLt, u.bodyLt, u.fireLt, pins⟩, fun z => Nat.lt_of_lt_of_le (v z) ha.nls⟩
  · rw [r32 64 (by decide) (by decide) (by decide), r32 68 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨off, o1, o2, o3, o4⟩ := q.cts hk
    have hpb := hP.cts hk off o1 (by omega)
    refine ⟨off, o1, o2, o3, fun k bn hb => ?_⟩
    have hkl := (List.getElem?_eq_some_iff.mp hb).1
    have ea : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
      have e : (103079215104 : W).toNat = 103079215104 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
    rw [e32 _ (by omega) (by omega) (by omega)]; exact o4 k bn hb

/-- Every row uses the pool below its end. -/
theorem CtW.pl28 {C : Ctx} {S : SPar} {nn p : Nat} {rl w : W} {m : W → W} {I : IdMap} {a : Atoms} {e : NM.L2.CEnt} (q : CtW C S m I nn a p rl w e) : RowPl C m rl w e (2 ^ 28) := by
  refine ⟨fun hk off h1 h2 => ?_, fun hk off h1 h2 => ?_, fun hk j re hj hf off h1 h2 => ?_⟩
  · obtain ⟨o, o1, -, o3, -⟩ := q.cts hk
    rw [nw_inj (a := off) (b := o) (by omega) (by omega) (Option.some.inj (h1.symm.trans o1))]; omega
  · obtain ⟨o, -, o2, o3, -⟩ := q.bod hk
    rw [nw_inj (a := off) (b := o) (by omega) (by omega) (Option.some.inj (h1.symm.trans o2))]; omega
  · obtain ⟨-, -, -, -, -, -, -, t8⟩ := q.recu hk
    obtain ⟨o, o1, -, o3, -⟩ := (t8 j re hj).1.pins hf
    rw [nw_inj (a := off) (b := o) (by omega) (by omega) (Option.some.inj (h1.symm.trans o1))]; omega

/-- **A row stays** when its words do; the store of the name lists may have grown. -/
theorem CtW.keepR {C : Ctx} {S S' : SPar} {nn p : Nat} {rl w : W} {m m' : W → W} {I : IdMap} {a a' : Atoms} {e : NM.L2.CEnt} (q : CtW C S m I nn a p rl w e) (hb : poolE S ≤ poolE S') (hS : ∀ p ps, S p ps → S' p ps) (ha : a.Ext a')
    (er : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k))
    (eb : ∀ k : W, k.toNat < 2 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k))
    (e32 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 104152956928 → ld32 C m' b = ld32 C m b)
    (eu : e.kind = 6 → ∀ (j : Nat) (k : W), j < e.rules.length → (rl + BitVec.ofNat 64 j).toNat < 2 ^ 25 → k.toNat < 32 → k.toNat % 4 = 0 →
      ld32 C m' (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + k) = ld32 C m (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + k))
    (e64 : ld64 C m' (94489280512 + w <<< (7 : Nat) + 56) = ld64 C m (94489280512 + w <<< (7 : Nat) + 56)) : CtW C S' m' I nn a' p rl w e :=
  q.keepP q.pl28 hb hS ha er eb (fun b b1 b2 b3 => e32 b b1 b2 (by omega)) eu e64

theorem CtW.keep {C : Ctx} {S S' : SPar} {nn p : Nat} {rl w : W} {m m' : W → W} {I : IdMap} {a a' : Atoms} {e : NM.L2.CEnt} (q : CtW C S m I nn a p rl w e) (hb : poolE S ≤ poolE S') (hS : ∀ p ps, S p ps → S' p ps) (ha : a.Ext a')
    (er : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k))
    (eb : ∀ k : W, k.toNat < 2 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k))
    (e32 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 105226698752 → ld32 C m' b = ld32 C m b)
    (e64 : ld64 C m' (94489280512 + w <<< (7 : Nat) + 56) = ld64 C m (94489280512 + w <<< (7 : Nat) + 56)) : CtW C S' m' I nn a' p rl w e :=
  q.keepR hb hS ha er eb (fun b b1 b2 b3 => e32 b b1 b2 (by omega)) (fun _ j k _ hr k1 k2 => e32 _ (by rw [rlA hr k1]; omega) (by rw [rlA hr k1]; omega) (by rw [rlA hr k1]; omega)) e64

/-- The row of a theorem, a definition or an axiom, from its words. -/
theorem CtW.plain {C : Ctx} {S : SPar} {nn : Nat} {rl : W} {m : W → W} {I : IdMap} {a : Atoms} {i pl k ty vl kd : Nat} {fl vw rk : W} {ps : List ConLeche.Name} {res rank : Option Nat} {reg : Bool}
    (hi : i < 2 ^ 25) (h : RowF C m (rowA i) (nw kd) fl (I.N ty) vw (nw pl) (nw ps.length) (nw k) (rsW res)) (hr : ld64 C m (rowA i + 56) = some rk)
    (h1 : 0 < kd) (h2 : kd < 4) (hf : fl &&& 16 = 0) (hf8 : fl &&& 8 = 0) (hk : k < 2 ^ 32) (hps : ps.length < 2 ^ 32) (hS : S pl ps) (hty : ty < nn) (hnl : a.nl ≤ 2 ^ 28) (hres : ∀ rs, res = some rs → rs < a.nl)
    (hv : kd = 2 → vw = I.N vl ∧ vl < nn ∧ rk = rkW rank ∧ (∀ r, rank = some r → r < 18446744073709551615) ∧ (fl &&& 1 = 0 ↔ reg = false)) :
    CtW C S m I nn a pl rl (nw i) { kind := kd, lps := ps, nlps := ps.length, ty := ty, val := vl, arity := k, res := res, rank := rank, reg := reg } := by
  have hr0 : ∀ {rs}, res = some rs → ld32 C m (rowA i + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < a.nl := fun {rs} e => by
    have := hres rs e; exact ⟨h.rs.trans (by rw [e]; rfl), by omega, this⟩
  exact {
    lt := by rw [nw_toNat (by omega)]; exact hi
    kind := ⟨h.kd, by show kd < 256; omega⟩
    flags := ⟨fl, h.fl, ⟨fun _ => rfl, fun _ => hf⟩, ⟨fun _ => rfl, fun _ => hf8⟩⟩
    arity := ⟨h.ar, hk⟩
    nlps := ⟨h.np, hps⟩
    lps := ⟨h.ls, hS⟩
    tbl := fun _ _ _ _ e => nomatch e
    val := fun e => ⟨by rw [← (hv e).1]; exact h.vl, (hv e).2.1⟩
    ctor := fun e => by have e : kd = 5 := e; omega
    ind := fun e => by have e : kd = 4 := e; omega
    gen := fun _ => ⟨fun e => h.rs.trans (by have e : res = none := e; rw [e]; rfl), fun rs e => hr0 e, h.ty, hty⟩
    bod := fun e => absurd rfl e
    recu := fun e => by have e : kd = 6 := e; omega
    ctnf := fun e => by have e : kd = 5 := e; omega
    cts := fun e => by have e : kd = 4 := e; omega
    pool := ⟨fun e => by have e : kd = 4 := e; omega, fun e => absurd rfl e, fun e => by have e : kd = 6 := e; omega⟩
    dfn := fun e => by
      obtain ⟨-, -, g1, g2, g3⟩ := hv e
      exact ⟨hr.trans (by rw [g1]), g2, fl, h.fl, g3⟩ }

/-- The words of the configuration that the checker reads. -/
def AreaCf (q : W) : Prop := (68719476784 ≤ q.toNat ∧ q.toNat < 68719476816) ∨ (68719476856 ≤ q.toNat ∧ q.toNat < 68719477760)

/-- The configuration stays when its words do and the five constants it asks about are not the new one. -/
theorem CfgTab.move {C : Ctx} {m m' : W → W} {φ φ' : HolFfiState σ} {a a' : Atoms} {cfg : LitCfg} {ct ct' : NM.L2.CTab} (h : CfgTab C m φ a cfg ct) (hφ : SameF φ φ') (ha : a.Ext a')
    (e : ∀ q, AreaCf q → m' q = m q)
    (c1 : ct' cfg.strTy = ct cfg.strTy) (c2 : ct' cfg.bytesTy = ct cfg.bytesTy) (c3 : ct' cfg.strOfList = ct cfg.strOfList) (c4 : ct' cfg.charOfNat = ct cfg.charOfNat) (c5 : ct' cfg.charC = ct cfg.charC) :
    CfgTab C m' φ' a' cfg ct' := by
  have ec : ∀ {p c}, AreaCf p → Cell C m p c → Cell C m' p c := fun hp q => ⟨by rw [ld64, e _ hp]; exact q.1, q.2⟩
  have ef : ∀ {p f}, AreaCf p → Flag C m p f → Flag C m' p f := fun hp ⟨w, q, r⟩ => ⟨w, by rw [ld64, e _ hp]; exact q, r⟩
  have hn : a'.name = a.name := ha.name
  have hi : ∀ (i : Nat) N, opNs[i]? = some N → AreaCf (68719477272 + nw i <<< (3 : Nat)) := fun i N q => by
    have q : i < 14 := (List.getElem?_eq_some_iff.mp q).1
    have e1 : (nw i).toNat = i := nw_toNat (by omega)
    unfold AreaCf
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1, show (68719477272 : W).toNat = 68719477272 from rfl]; omega
  constructor
  · exact h.instr.same hφ
  · exact ef (by unfold AreaCf; decide) h.natLit
  · exact ef (by unfold AreaCf; decide) h.byteLit
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.zero.1, h.zero.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.succ.1, h.succ.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.tru.1, h.tru.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.fls.1, h.fls.2⟩
  · rw [hn]; exact fun i N q => let ⟨c, c1, c2⟩ := h.ops i N q; ⟨c, ec (hi i N q) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.size; ⟨c, ec (by unfold AreaCf; decide) c1, c2⟩
  · rw [hn]; exact let ⟨c, c1, c2⟩ := h.get; ⟨c, ec (by unfold AreaCf; decide) c1, c2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.str.1, h.str.2⟩
  · rw [hn]; exact ⟨ec (by unfold AreaCf; decide) h.byt.1, h.byt.2⟩
  · rw [c1]; exact let ⟨f, c, c1, c2, c3⟩ := h.strT; ⟨f, c, ef (by unfold AreaCf; decide) c1, ec (by unfold AreaCf; decide) c2, c3⟩
  · rw [c2]; exact let ⟨c, c1, c2⟩ := h.bytT; ⟨c, ec (by unfold AreaCf; decide) c1, c2⟩
  · exact ec (by unfold AreaCf; decide) h.amk
  · exact ec (by unfold AreaCf; decide) h.u8
  · exact ec (by unfold AreaCf; decide) h.u8o
  · exact ec (by unfold AreaCf; decide) h.nil
  · exact ec (by unfold AreaCf; decide) h.cons
  · exact ec (by unfold AreaCf; decide) h.chr
  · exact ec (by unfold AreaCf; decide) h.chrO
  · exact ec (by unfold AreaCf; decide) h.strO
  · exact ec (by unfold AreaCf; decide) h.nat
  · rw [hn]; exact h.strN
  · rw [hn]; exact h.natN
  · rw [c3, c4, c5]; exact h.ofl


/-- A list of names of the store is known by its number and by its names. -/
theorem names_iff {C : Ctx} {m : W → W} {a : Atoms} (hr : Reps C m a) (hi : ∀ i j, a.name i = a.name j → i = j) {p q : Nat} {ps qs : List ConLeche.Name} (h : NmL C m a p ps) (h' : NmL C m a q qs) :
    ps = qs ↔ p = q := by
  obtain ⟨r, P, -, h26, L, -⟩ := hr.ls
  have row : ∀ {p ps}, NmL C m a p ps → 0 < p → (r p).nm = true ∧ ps = (r p).l.map a.name := fun {p ps} ⟨g1, g2⟩ p0 => by
    rcases g2 with ⟨rfl, -⟩ | ⟨-, k, k1, k2, k3, -, k5⟩
    · exact absurd p0 (Nat.lt_irrefl _)
    · obtain rfl : k = r p := k1.uniq (L.rows p g1) (by omega) k2 (Nat.le_trans (L.room p g1) L.cap.2)
      exact ⟨k3, k5⟩
  have nil : ∀ {p ps}, NmL C m a p ps → p = 0 → ps = [] := fun {p ps} ⟨_, g2⟩ p0 => by
    rcases g2 with ⟨-, e⟩ | ⟨g, -⟩
    · exact e
    · omega
  have nn : ∀ {p ps}, NmL C m a p ps → 0 < p → ps ≠ [] := fun {p ps} g p0 e => by
    have := (row g p0).2; rw [e] at this
    exact L.ne p p0 g.1 (List.map_eq_nil_iff.mp this.symm)
  rcases Nat.eq_zero_or_pos p with p0 | p0 <;> rcases Nat.eq_zero_or_pos q with q0 | q0
  · exact ⟨fun _ => p0.trans q0.symm, fun _ => (nil h p0).trans (nil h' q0).symm⟩
  · exact ⟨fun e => absurd (e.symm.trans (nil h p0)) (nn h' q0), fun e => by omega⟩
  · exact ⟨fun e => absurd (e.trans (nil h' q0)) (nn h p0), fun e => by omega⟩
  · obtain ⟨a1, a2⟩ := row h p0
    obtain ⟨b1, b2⟩ := row h' q0
    constructor
    · intro e
      refine L.dis p q h.1 h'.1 (a1.trans b1.symm) ?_
      rw [a2, b2] at e
      exact (List.map_inj_right fun x y => hi x y).mp e
    · rintro rfl; rw [a2, b2]

theorem RowF.keep {C : Ctx} {m m' : W → W} {i : Nat} {kd fl ty vl ls np ar rs : W} (hi : i < 2 ^ 25) (h : RowF C m (rowA i) kd fl ty vl ls np ar rs)
    (e : ∀ q : W, 94489280512 + 128 * i ≤ q.toNat → q.toNat < 94489280512 + 128 * i + 32 → m' q = m q) : RowF C m' (rowA i) kd fl ty vl ls np ar rs := by
  have r0 := rowA_nat hi
  have e8 : ∀ k : W, k.toNat < 3 → ld8 C m' (rowA i + k) = ld8 C m (rowA i + k) := fun k hk => by
    have := rowA_add hi (k := k) (by omega); have := align8_toNat (rowA i + k)
    exact ld8_congr (e _ (by omega) (by omega))
  have e32 : ∀ k : W, k.toNat < 28 → k.toNat % 4 = 0 → ld32 C m' (rowA i + k) = ld32 C m (rowA i + k) := fun k hk h4 => by
    have := rowA_add hi (k := k) (by omega); have := align8_toNat (rowA i + k)
    exact ld32_congr (by omega) (e _ (by omega) (by omega))
  have e0 := e8 0 (by decide)
  rw [show rowA i + 0 = rowA i from BitVec.add_zero _] at e0
  exact ⟨e0.trans h.kd, (e8 1 (by decide)).trans h.fl, (e8 2 (by decide)).trans h.cl, (e32 4 (by decide) (by decide)).trans h.ty, (e32 8 (by decide) (by decide)).trans h.vl, (e32 12 (by decide) (by decide)).trans h.ls,
    (e32 16 (by decide) (by decide)).trans h.np, (e32 20 (by decide) (by decide)).trans h.ar, (e32 24 (by decide) (by decide)).trans h.rs⟩

theorem peelN_le {s : State} : ∀ {k t n j}, peelN s k t = some n → j ≤ k → ∃ n', peelN s j t = some n'
  | _, t, _, 0, _, _ => ⟨t, rfl⟩
  | k + 1, t, n, j + 1, h, hj => by
    obtain ⟨a, b, h1, h2⟩ := peelN_step k t n h
    obtain ⟨n', h3⟩ := peelN_le (j := j) h2 (by omega)
    exact ⟨n', by rw [peelN, h1]; exact h3⟩
  | 0, _, _, j + 1, _, hj => absurd hj (by omega)

/-- One entry more. -/
def updN {α : Type} (f : Nat → α) (c : Nat) (x : α) : Nat → α := fun k => if k = c then x else f k
theorem updN_self {α : Type} (f : Nat → α) (c : Nat) (x : α) : updN f c x c = x := ite_eq_left rfl
theorem updN_ne {α : Type} (f : Nat → α) {c k : Nat} (x : α) (h : k ≠ c) : updN f c x k = f k := ite_eq_right h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp} {ch : W} {e : List Ent} {a' : Atoms}

/-- **The engine's invariant after a constant is installed**, of any kind: `E` is the row's entry, `cfg'` the literals' configuration after it. -/
theorem EPre.installedG (hV : EnvN (lvlSvc hctx hD hX slot S)) {l : List (Nat × Nat)} {cl : Lsp}
    (h : EPre (lvlSvc hctx hD hX slot S) (((tb C hD S Lp Rl nn slot cmp ch e).withSip l).withLsp cl) nn ty b s I fs) (hφ : SameF s.ffi s'.ffi)
    (hinj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) (hz : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none)
    (hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (typeLeaf2 fs (fs.ct c).ty))
    {c tn i pl k n : Nat} {fl vw kw r : W} {xs : List Nat} {m1 : W → W} {E : NM.L2.CEnt} {cfg' : LitCfg}
    (hc : c < 2 ^ 27) (c0 : c ≠ 0) (hq : InstQ C S fs I s.mem c kw fl vw tn xs i pl k n a' m1)
    (hm : ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → s'.mem q = m1 q)
    (hcl : ld8 C s'.mem (rowA i + 2) = some 0) (hw : CtW C (S.add pl (xs.map fs.atoms.name) s'.mem) s'.mem I nn a' pl r (nw i) E)
    (_hk0 : E.kind ≠ 0) (_hE1 : E.lps = xs.map fs.atoms.name) (hE2 : E.arity = k) (hE3 : E.ty = tn) (hE4 : E.tbl = none)
    (hE5 : E.kind = 5 → ∀ T np nf nl, (fs.ct T).tbl ≠ some (c, np, nf, nl)) (hcfg' : CfgTab C s'.mem s'.ffi a' cfg' (updN fs.ct c E)) (hnl : fs.cfg.natLit = true → cfg'.natLit = true) :
    (fs.ct c).kind = 0 ∧ EPre (lvlSvc hctx hD hX slot (S.add pl (xs.map fs.atoms.name) s'.mem))
      (((tb C hD (S.add pl (xs.map fs.atoms.name) s'.mem) (updN Lp c pl) (updN Rl c r) nn slot cmp ch e).withSip l).withLsp cl) nn ty b s' I
      (feSt (updN fs.ct c E) cfg' a' fs) := by
  obtain ⟨cells, hp, -⟩ := h.far
  have hJ := h.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  have hi := hq.lt
  have r0 := rowA_nat hi
  have hkd : (fs.ct c).kind = 0 := Decidable.byContradiction fun hk => by
    obtain ⟨w, y, w1, w2, w3, -⟩ := hcls.c c hc hk
    obtain ⟨w', w1', q⟩ := hct c hc
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
    have e : nw w.toNat = w := by simp [nw]
    have z := hq.rowE w.toNat (by rw [e]; exact w1) (Nat.pos_of_ne_zero fun q => w2 (BitVec.eq_of_toNat_eq q)) w3
    unfold rowA at z; rw [e] at z
    have := nw_inj (a := (fs.ct c).kind) (b := 0) (by have := q.kind.2; omega) (by decide) (Option.some.inj (q.kind.1.symm.trans z))
    exact hk this
  refine ⟨hkd, ?_⟩
  have la : ∀ q, LlOwn q → LvA q := fun q x => .inr (.inl x.ls)
  -- a word that the install does not write
  have o : ∀ q : W, q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → ¬ LlOwn q →
      ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → s'.mem q = s.mem q := fun q a1 a2 a0 a3 a4 a5 =>
    (hm q a5 a0).trans (hq.out q a1 a2 a3 a4 (by omega))
  have oc : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 105226698752 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 128) → s'.mem q = s.mem q :=
    fun q a1 a2 a3 a4 => o q (by omega) (by omega) (by omega) a3 (fun x => by have := (la q x).num; omega) a4
  have cx : ∀ c', c' < 2 ^ 27 → ld32 C s'.mem (cxC c') = ld32 C m1 (cxC c') := fun c' h' => by
    have := cxC_nat h'; have := align8_toNat (cxC c')
    exact ld32_congr (by omega) (hm _ (by omega) (by omega))
  have own : ld32 C s'.mem (cxC c) = some (nw i) := (cx c hc).trans hq.own
  have oth : ∀ c', c' < 2 ^ 27 → c' ≠ c → ld32 C s'.mem (cxC c') = ld32 C s.mem (cxC c') ∧ ∀ j, j < 2 ^ 25 → ld32 C s.mem (cxC c') = some (nw j) → j ≠ i := fun c' h' hne =>
    ⟨(cx c' h').trans (hq.oth c' h' hne).1, (hq.oth c' h' hne).2⟩
  -- the store of the lists
  have hR : RepsN C (S.add pl (xs.map fs.atoms.name) s'.mem) s'.mem a' := by
    obtain ⟨z1, z2, z3⟩ := hq.rep s'.mem
    have fr : ∀ q, AtA q → s'.mem q = m1 q := fun q hq => by
      have := hq.imp LvA.num LtA.num
      exact hm q (by omega) (by omega)
    exact ⟨z1.frame hD fun q hq => fr q (.inl hq), fun p ps q => (z2 p ps q).frame z1.n26 (.refl _) fun x hx => fr x (.inl (la x hx)), z3.frame hD.reg rfl rfl fun q hq => fr q (.inr hq)⟩
  have cap := hp.evm.nod.cap
  -- the table
  have hct' : CtTab C (S.add pl (xs.map fs.atoms.name) s'.mem) (updN Lp c pl) (updN Rl c r) nn s'.mem I a' (updN fs.ct c E) := fun c' h' => by
    by_cases hne : c' = c
    · subst hne
      refine ⟨nw i, own, ?_⟩
      rw [updN_self, updN_self, updN_self]; exact hw
    · obtain ⟨w, w1, q⟩ := hct c' h'
      have e' : nw w.toNat = w := by simp [nw]
      have hwt := q.lt
      have wi : w.toNat ≠ i := (oth c' h' hne).2 w.toNat hwt (by rw [e']; exact w1)
      refine ⟨w, (oth c' h' hne).1.trans w1, ?_⟩
      rw [updN_ne _ _ hne, updN_ne _ _ hne, updN_ne _ _ hne]
      refine q.keep (Nat.le_of_eq (congrArg BitVec.toNat ((o _ (by decide) (by decide) (by decide) (by decide) (fun x => by have := (la _ x).num; revert this; decide) (by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega)).trans (hcfg.fe _ (by unfold AreaG; decide))).symm)) (fun _ _ => .inl) hq.more.ext (fun k k1 k2 _ => ?_) (fun k k1 => ?_) (fun q q1 q2 q3 => ?_) (ld64_congr' ?_)
      · have := ctA hwt k1; have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
        exact ld32_congr (by omega) (oc _ (by omega) (by omega) (by omega) (by omega))
      · have := ctA hwt (k := k) (by omega); have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
        exact ld8_congr (oc _ (by omega) (by omega) (by omega) (by omega))
      · have := align8_toNat q
        exact ld32_congr q1 (oc _ (by omega) (by omega) (by omega) (by omega))
      · have := ctA hwt (k := 56) (by decide); have e56 : (56 : W).toNat = 56 := rfl
        exact oc _ (by omega) (by omega) (by omega) (by omega)
  refine h.front (S' := S.add pl (xs.map fs.atoms.name) s'.mem) hV hφ (fun q q1 q2 q3 => ?_) (hp.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun q hq' => ?_) hq.more.ext hR hct' ⟨hcfg', fun _ _ => rfl⟩ ?_ ?_ hnl
  · unfold AreaG at q1; unfold AreaCt at q2
    exact o q (by omega) (by omega) (by omega) (by omega) (fun x => q3 (la q x)) (by omega)
  · unfold AreaN at hq'
    exact o q (by omega) (by omega) (by omega) (by omega) (fun x => by have := (la q x).num; omega) (by omega)
  · refine ⟨fun T tc np nf nl z1 z2 => ?_, fun x y hx hy => ?_, fun x hx => ?_, ?_⟩
    · have t1 : T ≠ c := fun e' => by rw [e', updN_self, hE4] at z1; exact nomatch z1
      rw [updN_ne _ _ t1] at z1
      have t2 : tc ≠ c := fun e' => by rw [e', updN_self] at z2; rw [e'] at z1; exact hE5 z2 T np nf nl z1
      rw [updN_ne _ _ t2] at z2 ⊢
      exact hmo.cnt T tc np nf nl z1 z2
    · obtain ⟨_, _, g1⟩ := hct' x hx
      obtain ⟨_, _, g2⟩ := hct' y hy
      exact names_iff hR.1 (by rw [hq.more.ext.name]; exact hinj) (hR.2.1 _ _ g1.lps.2) (hR.2.1 _ _ g2.lps.2)
    · by_cases e' : x = c
      · rw [e', updN_self]; have := hq.pl26; omega
      · rw [updN_ne _ _ e']; exact hmo.lpLt x hx
    · rw [updN_ne _ _ (Ne.symm c0)]; exact hmo.zero
  · have pct : ∀ ct' j t, peelN (NM.L2.setCt ct' fs.cfg fs) j t = peelN fs j t := fun ct' j t => peelN_nodes (s := fs) (t := NM.L2.setCt ct' fs.cfg fs) rfl j t
    have nk : ∀ c', (fs.ct c').kind ≠ 0 → c' ≠ c := fun c' z e' => z (by rw [e']; exact hkd)
    refine ⟨⟨fun c' z => updN_ne _ _ (nk c' z), hz⟩, hd, fun c' w h' z w1 => ⟨(oth c' h' (nk c' z)).1.trans w1, ?_⟩, fun c' h' z1 z2 => ?_, fun c' c'' w h' h'' z1 z2 w1 w2 => ?_, fun c' h' z j hj => ?_⟩
    · obtain ⟨w', w1', q⟩ := hct c' h'
      obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
      have e' : nw w.toNat = w := by simp [nw]
      have hwt := q.lt
      have wi : w.toNat ≠ i := (oth c' h' (nk c' z)).2 w.toNat hwt (by rw [e']; exact w1)
      have := ctA hwt (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
      exact ld8_congr (oc _ (by omega) (by omega) (by omega) (by omega))
    · have e' : c' = c := Decidable.byContradiction fun x => z2 (by rw [updN_ne _ _ x]; exact z1)
      subst e'
      refine ⟨nw i, own, fun x => ?_, by rw [nw_toNat (by omega)]; exact hi, hcl⟩
      have := nw_inj (a := i) (b := 0) (by omega) (by decide) x; have := hq.pos; omega
    · have old : ∀ x w, x < 2 ^ 27 → x ≠ c → ld32 C s'.mem (cxC x) = some w → ld32 C s'.mem (cxC c) = some w → False := fun x w hx hne g1 g2 =>
        (oth x hx hne).2 i hi (((oth x hx hne).1.symm.trans g1).trans (g2.symm.trans own)) rfl
      by_cases d1 : c' = c <;> by_cases d2 : c'' = c
      · rw [d1, d2]
      · subst d1; exact (old c'' w h'' d2 w2 w1).elim
      · subst d2; exact (old c' w h' d1 w1 w2).elim
      · rw [updN_ne _ _ d1] at z1; rw [updN_ne _ _ d2] at z2
        exact hcls.ci c' c'' w h' h'' z1 z2 ((oth c' h' d1).1.symm.trans w1) ((oth c'' h'' d2).1.symm.trans w2)
    · show ∃ t, peelN (NM.L2.setCt _ _ fs) j (updN fs.ct c _ c').ty = some t
      have hj : j ≤ (updN fs.ct c _ c').arity := hj
      by_cases d1 : c' = c
      · subst d1
        rw [updN_self] at hj ⊢
        rw [hE2] at hj; rw [hE3]
        obtain ⟨t, ht'⟩ := peelN_le hq.pi.peel hj
        exact ⟨t, (pct _ _ _).trans ht'⟩
      · have z : (updN fs.ct c _ c').kind ≠ 0 := z
        rw [updN_ne _ _ d1] at hj z ⊢
        obtain ⟨t, ht'⟩ := hcls.ar c' h' z j hj
        exact ⟨t, (pct _ _ _).trans ht'⟩
end

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.installedG
