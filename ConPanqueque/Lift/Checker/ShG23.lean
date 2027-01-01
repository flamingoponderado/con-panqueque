import ConPanqueque.Lift.Checker.ShG22

/-!
# the head machine: the end

`run_exit`: the whole term, built.  `run_exitF`: the field that was asked for, of a constructor with all its arguments.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem ld_row {C : Ctx} (hC : Dm C) (m : W → W) {w o : Nat} (hw : w < 2 ^ 25) (ho : o % 4 = 0) (h1 : o < 128) : ∃ v, v < 2 ^ 32 ∧ ld32 C m (94489280512 + nw w <<< (7 : Nat) + nw o) = some (nw v) := by
  rw [nw_shl (by omega), show (94489280512 : W) = nw 94489280512 from rfl, nw_add, nw_add]
  refine ⟨_, ?_, ld32_rd hC (by omega) (by omega) (by omega)⟩
  unfold rd; split <;> first | exact Nat.mod_lt _ (by decide) | exact Nat.div_lt_of_lt_mul (BitVec.isLt _)

theorem and4 (a b c d : W) : Flapjack.wordOpHOL Flapjack.BinOp.and [a, b, c, d] = some (a &&& (b &&& (c &&& d))) := by
  show some (a &&& (b &&& (c &&& (d &&& BitVec.ofInt 64 (-1))))) = _
  rw [show (BitVec.ofInt 64 (-1)) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

theorem and04 {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S] : ((if P then (1 : W) else 0) &&& ((if Q then 1 else 0) &&& ((if R then 1 else 0) &&& if S then 1 else 0))) ≠ 0 → P ∧ Q ∧ R ∧ S := by
  by_cases h1 : P <;> by_cases h2 : Q <;> by_cases h3 : R <;> by_cases h4 : S <;> simp [h1, h2, h3, h4]

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat} {d : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {g g0 : Gs} {s0 : St σ}
variable (K : Kx p φ X) (hG : Cg R op t) (h0 : At p R φ N s0 g0) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616)
include K hG h0 tk

theorem run_end {s : St σ} {Q : W → St σ → Prop} {r : W} {c0 c1 c2 c3 c4 c5 c6 : W} {L : List W} (hA : At p (Rn s0.mem g0 (t + 65536) d s.mem g) φ N s g) (hQ : ∀ s', At p R φ N s' g → Up g0 g → Q r s') : wp (run_69 p.C (r :: c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: nw t :: L)) (popQ List.tail (retQ Q)) X s := by
  delta run_69
  exact out_wp K hG h0 ⟨hA.inv, hA.r.bs, hA.ffi, hA.clk⟩ fun s' h1 h2 => wp_pure (hQ s' h1 h2)

/-- **The term.** -/
theorem run_exit {s : St σ} {e dl want : W} (hw : want = 0) (hA : At p (Rn s0.mem g0 (t + 65536) d s.mem g) φ N s g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) :
    wp (run_70 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (retQ (Fc p R φ N g0 E (.rd E ·))) X s := by
  have ht : ssp s0.mem = t := hG.ss _ _ h0.r
  delta run_70
  fds K.ctx
  obtain ⟨l, L1, L2⟩ := hM.lv.lvc
  have sh := hM.sh
  refine wp_popS (wp_seqS (wp_pos hw (cA hA (by show wp (Nm.l_sc_rb p.C (nw x) (nw top) (nw sp) (nw (t + 16384)) lw) _ _ _; rw [← sh.1]; exact sc_rb_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) hA.dec hM.dx hM.fr L1 hM.rn L2 (by omega) hM.ar) fun s2 g2 r h2 u2 hr => wp_pure ?_)))
  obtain ⟨h2, -⟩ := nxt K ht tk hM h2
  exact run_end K hG h0 tk h2 fun s3 h3 u3 => ⟨g2, r, rfl, ⟨_, hr, hM.rd, hM.ls, hM.all hA.r.env⟩, h3, u3⟩

/-- **A field.** -/
theorem run_exitF {s : St σ} {e dl want : W} {sn c : Nat} (hw : want = nw (c + 2 ^ 32 * sn)) (hs : sn < 2 ^ 27) (c32 : c < 2 ^ 32) (hw0 : c + 2 ^ 32 * sn ≠ 0) (htb : c ≠ 0 → ∃ tb, p.env.findTable? (g0.A.name sn) = some tb)
    (hA : At p (Rn s0.mem g0 (t + 65536) d s.mem g) φ N s g) (u0 : Up g0 g) (hM : Mst p E t d lw x top sp n v I Y as s.mem g) :
    wp (run_70 p.C [lw, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (retQ (FcW p R φ N g0 E sn c)) X s := by
  have hC := K.hY.dm
  have ht : ssp s0.mem = t := hG.ss _ _ h0.r
  have q0 : want ≠ 0 := fun h => hw0 ((nw_iff (b := 0) (by omega) (by decide)).1 (hw.symm.trans h))
  have e1 : want >>> (32 : Nat) = nw sn := by rw [hw, nw_shr (by omega)]; exact congrArg nw (by omega)
  have e2 : want &&& 4294967295 = nw c := by rw [hw, show (4294967295 : W) = nw (2 ^ 32 - 1) from rfl, nw_and (by omega)]; exact congrArg nw (by omega)
  have sh := hM.sh
  have lo := hM.lo
  have dh := hA.r.dh
  obtain ⟨Rl, row⟩ := K.hT.row
  delta run_70
  fds K.ctx
  refine wp_popS (wp_seqS (wp_neg q0 ?_))
  have no : ∀ {s1 : St σ} {b0 b1 b2 b3 b4 b5 b6 : W} {L : List W}, At p (Rn s0.mem g0 (t + 65536) d s1.mem g) φ N s1 g → wp (PM.pure (SR.norm (0 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: nw t :: L))) (seqQ (run_69 p.C) (popQ List.tail (retQ (FcW p R φ N g0 E sn c))) X) X s1 := fun h =>
    wp_pure (run_end K hG h0 tk h fun s3 h3 u3 => ⟨g, h3, u3, .inl rfl⟩)
  obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := hA.inv.dec hC hM.dx
  refine wp_ev r1 (wp_ite (fun q => ?_) fun _ => no hA)
  obtain rfl := (tgt t1 (by decide)).1 q
  obtain ⟨k0, us, rfl⟩ : ∃ k us, Y = .const k us := by cases rr; exact ⟨_, _, rfl⟩
  clear rr r1 t1 q
  obtain ⟨-, a, ls, r1, r2, a27, l1, l2, rfl, rfl⟩ := hA.inv.rdConst hC hM.dx
  obtain ⟨L1, L2⟩ := K.hT.ll _ _ hA.inv ls l1
  obtain ⟨w, hw1⟩ := row _ _ hA.inv sn hs
  obtain ⟨w', hw2⟩ := row _ _ hA.inv a a27
  obtain ⟨v80, v80', s80⟩ := ld_row (o := 80) hC s.mem hw1.lt (by decide) (by decide)
  obtain ⟨v84, v84', s84⟩ := ld_row (o := 84) hC s.mem hw1.lt (by decide) (by decide)
  obtain ⟨v88, v88', s88⟩ := ld_row (o := 88) hC s.mem hw1.lt (by decide) (by decide)
  obtain ⟨v92, v92', s92⟩ := ld_row (o := 92) hC s.mem hw1.lt (by decide) (by decide)
  obtain ⟨v20, v20', s20⟩ := ld_row (o := 20) hC s.mem hw2.lt (by decide) (by decide)
  obtain ⟨ln, ln', sln⟩ : ∃ v, v < 2 ^ 32 ∧ ld32 p.C s.mem (91268055040 + nw v92 <<< (4 : Nat) + 4) = some (nw v) := by
    rw [nw_shl (by omega), show (91268055040 : W) = nw 91268055040 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
    refine ⟨_, ?_, ld32_rd hC (by omega) (by omega) (by omega)⟩
    unfold rd; split <;> first | exact Nat.mod_lt _ (by decide) | exact Nat.div_lt_of_lt_mul (BitVec.isLt _)
  have ix : ld32 p.C s.mem (98784247808 + want >>> (32 : Nat) <<< (2 : Nat)) = some (nw w) := by rw [e1]; exact hw1.ix
  have el : ((nw (t + 16384) - nw sp) >>> (3 : Nat) : W) = nw as.length := by rw [nw_sub (by omega) (by omega), nw_shr (by omega)]; exact congrArg nw (by omega)
  refine wp_ev r1 (wp_ev ix (wp_ev s80 (wp_ite (fun q1 => ?_) fun _ => no hA)))
  refine wp_ev ix (wp_ev s84 (wp_ev ix (wp_ev s88 (wp_ite (fun q2 => ?_) fun _ => no hA))))
  refine wp_ev ix (wp_ev s88 (wp_ev r1 (wp_ev hw2.ix (wp_ev s20 (wp_ev ix (wp_ev s84 (wp_ev ix (wp_ev s88 (wp_ev r2 (wp_ev L1 (wp_ev ix (wp_ev s92 (wp_ev sln (wp_ev r1 (wp_ev hw2.ix (wp_ev hw2.kd ?_))))))))))))))))
  refine wp_ev (a := (if (want &&& 4294967295) - 1 < nw v88 then 1 else 0) &&& ((if nw v84 + nw v88 ≤ nw v20 then 1 else 0) &&& ((if nw (g.A.lvls ls).length = nw ln then 1 else 0) &&& if nw (kindOf (p.env.find? (g.A.name a))) = 5 then 1 else 0))) (and4 _ _ _ _) (wp_ite (fun _ => no hA) fun q3 => ?_)
  obtain ⟨q4, q5, q6, q7⟩ := and04 q3
  clear q3
  rw [e2] at q4
  have c0 : c ≠ 0 := fun h => by
    subst h
    have : ((nw 0 - 1 : W)) = nw (2 ^ 64 - 1) := by decide
    rw [this, nw_lt (by decide) (by omega)] at q4; omega
  have e3 : (nw c - 1 : W) = nw (c - 1) := by rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega)]
  rw [e3, nw_lt (by omega) (by omega)] at q4
  obtain ⟨tb, htb⟩ := htb c0
  have nsn : g.A.name sn = g0.A.name sn := by rw [u0.A.name]
  rw [← nsn] at htb
  obtain ⟨np32, nf32, tc, ql, o, t80, tc27, tcn, t84, t88, t92, tq, -⟩ := hw1.tbl tb htb
  have un : ∀ {a b : Nat} {o : Option W}, o = some (nw a) → o = some (nw b) → a < 2 ^ 64 → b < 2 ^ 64 → a = b := fun h1 h2 h3 h4 => (nw_iff h3 h4).1 (Option.some.inj (h1.symm.trans h2))
  obtain rfl : v80 = tc := un s80 t80 (by omega) (by omega)
  obtain rfl : v84 = tb.numParams := un s84 t84 (by omega) (by omega)
  obtain rfl : v88 = tb.numFields := un s88 t88 (by omega) (by omega)
  obtain ⟨lo', -, ln1, ln2, -⟩ := K.hT.ln _ _ hA.inv _ _ tq
  have ev92 : nw v92 = nw ql := Option.some.inj (s92.symm.trans t92)
  rw [ev92] at sln
  have ln2 : tb.levelParams.length < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ln2
  obtain rfl : ln = tb.levelParams.length := un sln ln1 (by omega) (by omega)
  obtain rfl : a = v80 := (nw_iff (by omega) (by omega)).1 q1
  have q2 : ((nw (t + 16384) - nw sp) >>> (3 : Nat) : W) = nw tb.numParams + nw tb.numFields := q2
  rw [el, nw_add] at q2
  have hlen := (nw_iff (by omega) (by omega)).1 q2
  have hl := (nw_iff (by omega) (by omega)).1 q6
  obtain ⟨cv, nP, nF, TT, hct⟩ := kind_ctor ((nw_iff (b := 5) (by have := kind_lt (p.env.find? (g.A.name a)); omega) (by decide)).1 q7)
  obtain ⟨_, _, ar, _, -, -, -, -, -, g1, g2, g3, -⟩ := hw2.gen _ hct
  obtain rfl : v20 = ar := un s20 g1 (by omega) (by omega)
  rw [nw_add, nw_le (by omega) (by omega)] at q5
  have har := (g3 _).1 q5
  have hk : tb.numParams + (c - 1) < as.length := by omega
  have hak := hM.ar _ hk
  obtain ⟨c1, c2, c3, c4, c5⟩ := hA.r.env _ _ hak
  refine wp_ev ix (wp_ev s84 (wp_ev (a := s.mem (nw (sp + 8 * (tb.numParams + (c - 1))))) ?_ (wp_popS ?_)))
  · show ld64 _ _ (nw sp + (nw tb.numParams + ((want &&& 4294967295) - 1)) <<< (3 : Nat)) = _
    rw [e2, e3, nw_add, nw_shl (by omega), nw_add]; exact ld64_nw hC (by omega) (by omega) (by omega)
  refine cA hA (sc_fo_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) hA.dec c5) fun s2 g2 r h2 u2 hr => wp_pure ?_
  obtain ⟨h2, -⟩ := nxt K ht tk hM h2
  obtain ⟨us', hf, hus⟩ : ∃ us', inl I v n (.const (g.A.name a) (g.A.lvls ls)) 0 = .const (g.A.name a) us' ∧ us'.length = (g.A.lvls ls).length := ⟨_, rfl, List.length_map _⟩
  have hrd := hM.rd
  have hls := (leaves_mkAppN_inv hM.ls).2
  rw [hf] at hrd
  have hF : (Expr.mkAppN (.const (g.A.name a) us') as).getAppFn = .const (g.A.name a) us' := by rw [Expr.getAppFn_mkAppN]; rfl
  have hAs : (Expr.mkAppN (.const (g.A.name a) us') as).getAppArgs = as := by rw [Expr.getAppArgs_mkAppN]; rfl
  have hfp : p.env.findProj? (g.A.name sn) (c - 1) = some (tb.entry (c - 1)) := by unfold Env.findProj?; rw [htb]; exact if_pos q4
  have hd := Der.proj (e := Expr.mkAppN (.const (g.A.name a) us') as) (entry := tb.entry (c - 1)) hfp (by rw [hF]; exact congrArg (Expr.const · _) tcn) q4 (by rw [hAs]; exact hlen) (by rw [hus]; exact hl) (by rw [show (tb.entry (c - 1)).ctor = tb.ctor from rfl, ← tcn]; exact hct) (by rw [hAs, hlen]; exact har)
  have hd : Der p.env (.rd (.proj (g.A.name sn) (c - 1) (Expr.mkAppN (.const (g.A.name a) us') as)) as[tb.numParams + (c - 1)]) := by
    have e : as.getD (tb.numParams + (c - 1)) (.bvar 0) = as[tb.numParams + (c - 1)] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [hAs] at hd; rw [← e]; exact hd
  exact run_end K hG h0 tk h2 fun s3 h3 u3 => ⟨g2, h3, u3, .inr ⟨c0, r, rfl, _, hr, by rw [← nsn]; exact .rdTrans (.rdArg hrd) hd, hls _ (List.getElem_mem hk), hM.arg hA.r.env _ (List.getElem_mem hk)⟩⟩
end

end ConPanqueque.Lift.Sh
