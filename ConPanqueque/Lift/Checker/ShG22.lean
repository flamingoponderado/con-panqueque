import ConPanqueque.Lift.Checker.ShG21

/-!
# the head machine: recursors

`iota_rd`: the rule of computation, from what the machine has tested.  `case_rec`: a recursor with its major premise.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem cvl_len {env : Env} : ∀ {as bs : List Expr}, Der env (.cvl as bs) → as.length = bs.length := by
  intro as
  induction as with
  | nil => intro bs h; cases h; rfl
  | cons a as ih => intro bs h; cases h with | cvlCons _ h => rw [List.length_cons, List.length_cons, ih h]

theorem comp_one {rl : RecRule} {cnP rP : Nat} {lps cl : List Name} {us : List Level} {A B : List Expr} : (recFireComparands rl cnP lps us cl A rP).1 = (recFireComparands rl cnP lps us cl B rP).1 := by
  unfold recFireComparands; cases rl.fire <;> rfl

theorem args_const {k : Name} {us : List Level} {as : List Expr} : (Expr.mkAppN (.const k us) as).getAppArgs = as := by
  rw [Expr.getAppArgs_mkAppN]; rfl

/-- **The rule of computation.** -/
theorem iota_rd {env : Env} {c cj T : Name} {us usj : List Level} {cv cvj : ConstantVal} {mI rP cnP cnF : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule} {as : List Expr} {M : Expr} (hc : env.find? c = some (.recInfo cv mI rP isK rules)) (hmi : mI < as.length) (hrP : rP ≤ mI)
    (hu : us.length = cv.levelParams.length) (hmaj : Der env (.rds as[mI] M)) (hM : M.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj cnP cnF T)) (hr : rules.find? (fun r => r.ctor == cj) = some rl) (hl : M.getAppArgs.length = cnP + rl.nfields)
    (hp : (Expr.peelPis (mI + 1) cv.type).isSome = true) (h : CertP env isK T cvj cnP cv us usj rl rP mI (as.take mI) M.getAppArgs) :
    Der env (.rd (Expr.mkAppN (.const c us) as) (Expr.mkAppN (rl.iotaReduct cv.levelParams us rP (as.take rP ++ M.getAppArgs.drop cnP)) (as.drop (mI + 1)))) := by
  obtain ⟨c3, residual, h1, h2, h3, h4, h5, h6⟩ := h
  have e : Expr.mkAppN (.const c us) as = Expr.mkAppN (Expr.mkAppN (.const c us) (as.take (mI + 1))) (as.drop (mI + 1)) := by rw [← mkAppN_app, List.take_append_drop]
  have tk : ∀ {k}, k ≤ mI → (as.take (mI + 1)).take k = as.take k := fun h => by rw [List.take_take, Nat.min_eq_left (by omega)]
  have tk' : ∀ {k}, k ≤ mI → (as.take mI).take k = as.take k := fun h => by rw [List.take_take, Nat.min_eq_left h]
  have c2 : c3 = true → (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take mI) rP).2 = (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take (mI + 1)) rP).2 := fun q => by
    have h3 := cvl_len (h3 q)
    revert h3
    unfold recFireComparands
    cases rl.fire with
    | nested lvls pins => intro _; dsimp only; rw [tk hrP, tk' hrP]
    | _ =>
      dsimp only; intro h3
      have le : cnP ≤ mI := by simp only [List.length_take] at h3; omega
      rw [tk le, tk' le]
  rw [e]
  refine rd_mkAppN ?_ _
  have ar : (Expr.mkAppN (.const c us) (as.take (mI + 1))).getAppArgs = as.take (mI + 1) := args_const
  have := Der.iota (env := env) (e := Expr.mkAppN (.const c us) (as.take (mI + 1))) (residual := residual) (c3 := c3) (major := M) (rl := rl) (cvj := cvj) (cnP := cnP) (cnF := cnF) (T := T) (usj := usj)
    (by rw [Expr.getAppFn_mkAppN]; rfl) hc (by rw [ar, List.length_take]; omega) hu (by rw [ar, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take]; omega), Option.getD_some, List.getElem_take]; exact hmaj) hM hcj hr hl (by rw [ar, comp_one (B := as.take mI)]; exact h1)
    (by rw [ar, comp_one (B := as.take mI)]; exact h2) (fun q => by rw [ar, ← c2 q]; exact h3 q) hp h4 h5 (fun q q' => by rw [ar, tk (Nat.le_refl _)]; exact h6 q q')
  rw [ar, tk hrP] at this; exact this

section
variable {σ α : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {m0 mc : W → W} {g0 gc : Gs} {T T' t : Nat} {d d' : Den} {E : Expr} {lw : W} {x top sp n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} {as : List Expr} {m m' : W → W} {g g' : Gs}
variable (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (ht : ssp m0 = t) (tk : 143881404416 ≤ t ∧ t % 8 = 0 ∧ t + 65536 ≤ 148176367616) (hE : Sb g0.op E)
include K ih ht tk hE

set_option maxHeartbeats 1600000 in
/-- **A recursor.** -/
theorem case_rec {s : St σ} {c : Nat} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {a0 a2 e dl want : W} {Q : SR → St σ → Prop} (hA : At p (Rn m0 g0 (t + 65536) d s.mem g) φ N s g)
    (hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s.mem g) (c27 : c < 2 ^ 27) (hc : p.env.find? (g.A.name c) = some (.recInfo cv mI rP isK rules))
    (hQ : ∀ b0 b1 b2 vs s', Run p φ N m0 g0 t E e want vs s' → Q (.cont (b0 :: b1 :: b2 :: vs)) s') (hB : ∀ b0 b1 b2 vs s', Run p φ N m0 g0 t E e want vs s' → Q (.brk (b0 :: b1 :: b2 :: vs)) s') (hN : ∀ b0 b1 b2 vs s', Run p φ N m0 g0 t E e want vs s' → Q (.norm (b0 :: b1 :: b2 :: vs)) s') :
    wp (run_60 p.C [a0, nw c, a2, 0, nw x, nw (t + 61440), nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) Q X s := by
  have hC := K.hY.dm
  obtain ⟨Rl, row⟩ := K.hT.row
  generalize hz : nw (t + 61440) = z
  have run0 : ∀ {s' : St σ} {g' : Gs}, At p (Rn m0 g0 (t + 65536) d s'.mem g') φ N s' g' → Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s'.mem g' → Run p φ N m0 g0 t E e want [0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] s' :=
    fun h1 h2 => ⟨_, d, 0, x, top, sp, _, n, v, _, _, as, by rw [← hz], h1, h2⟩
  have hall := hM.sb hE hA.r.env
  have lvs := leaves_mkAppN_inv hM.ls
  delta run_60
  refine wp_seqS (cTick K (rn_clo K ht tk) hA fun _ s1 h1 => wp_pure ?_)
  obtain ⟨h1, hM⟩ := nxt K ht tk hM h1
  clear hA
  have sh := hM.sh
  have dh := h1.r.dh
  have lo := hM.lo
  have hhi := hM.hi
  obtain ⟨w, hw⟩ := row _ _ h1.inv c c27
  obtain ⟨m32, hrP, rmi, rrp, rru, rnr, rlt, rrl⟩ := hw.recu _ _ _ _ _ hc
  delta run_59
  refine wp_ev hw.ix (wp_ev rmi (wp_popS (wp_seqS ?_)))
  have el : ((nw (t + 16384) - nw sp) >>> (3 : Nat) : W) = nw as.length := by rw [nw_sub (by omega) (by omega), nw_shr (by omega)]; exact congrArg nw (by omega)
  refine wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 h1 hM))) fun q => wp_pure ?_
  have hmi : mI < as.length := by
    have q : ¬ (nw (t + 16384) - nw sp) >>> (3 : Nat) ≤ nw mI := q
    rw [el, nw_le (by omega) (by omega)] at q; omega
  clear q
  delta run_58
  obtain ⟨-, _, ls, -, r2, -, l1, l2, -, eus⟩ := h1.inv.rdConst hC hM.dx
  obtain ⟨L1, L2⟩ := K.hT.ll _ _ h1.inv ls l1
  obtain ⟨_, _, ar, _, -, g2', g3, -, -, g6, ar32, g7, -⟩ := hw.gen _ hc
  refine wp_ev r2 (wp_ev L1 (wp_ev hw.ix (wp_ev g3 (wp_seqS (wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 h1 hM))) fun q => wp_pure ?_)))))
  have hu : us.length = cv.levelParams.length := by
    obtain ⟨_, -, -, h3, -⟩ := K.hT.ln _ _ h1.inv _ _ g2'
    have h3 : cv.levelParams.length < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h3
    have q : nw (g.A.lvls ls).length = nw cv.levelParams.length := Classical.not_not.1 q
    rw [eus]; exact (nw_iff (by omega) (by omega)).1 q
  clear q r2 L1 L2 l1 l2 eus g3 g2'
  delta run_57
  refine wp_ev hw.ix (wp_ev g6 (wp_seqS (wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 h1 hM))) fun q => wp_pure ?_)))
  have hpp : (Expr.peelPis (mI + 1) cv.type).isSome = true := by
    have q : ¬ nw ar ≤ nw mI := q
    rw [nw_le (by omega) (by omega)] at q
    exact (g7 _).1 (by omega)
  clear q g6 g7 hw rmi rrp rru rnr rrl
  -- the major premise
  delta run_56
  have ea : (nw sp + nw mI <<< (3 : Nat) : W) = nw (sp + 8 * mI) := by rw [nw_shl (by omega), nw_add]
  have hak := hM.ar mI hmi
  obtain ⟨c1, c2, c3, c4, c5⟩ := h1.r.env _ _ hak
  have skM : Sb g0.op as[mI] := hall.2.1 _ (List.getElem_mem hmi)
  have lvM : LeavesSub as[mI] E := lvs.2 _ (List.getElem_mem hmi)
  fds K.ctx
  refine wp_ev (a := s1.mem (nw (sp + 8 * mI))) (by show ld64 _ _ (nw sp + nw mI <<< (3 : Nat)) = _; rw [ea]; exact ld64_nw hC (by omega) (by omega) (by omega)) ?_
  refine wp_popS (wp_seqS (cA h1 (sc_fo_wp K.ctx K.hY K.hS K.hφ (rn_cle K ht tk) (fun _ _ h => h.env) h1.dec c5) fun s2 g2 m2 h2 u2 hm2 => wp_pure ?_))
  obtain ⟨h2, hM⟩ := nxt K ht tk hM h2
  delta run_55
  refine cell_st K (d' := d) (w := nw m2) (by omega) tk.2.2 h2 (k := sp + 8 * mI) (by omega) (by omega) (by omega) rfl ⟨Nat.le_refl _, dh.2.2⟩ (fun _ _ => rfl) (.inr (.inr ⟨rfl, by rw [hak]; exact Option.some_ne_none _⟩)) (fun E' hE' => ?_) ea fun s3 h3 a1 a2 _ => ?_
  · rw [hak] at hE'; obtain rfl := Option.some.inj hE'
    exact ⟨(h2.r.dk _ _ hak).2.2, c4, .inl ⟨m2, rfl, hm2⟩⟩
  have hM := hM.above (m' := s3.mem) (fun c E h => (h2.r.dk c E h).2.2) (.inr (by rw [h3.r.bs.top]; exact h3.r.dh.2.2)) fun j j1 j2 => a2 j (by omega) (by omega)
  clear a1 a2 c1 c2 c3 c5 h1 h2
  have nm : ∀ {g' : Gs}, Up g g' → g'.A.name c = g.A.name c := fun u => by rw [u.A.name]
  fds K.ctx
  refine cFc h3 (fun hc' => (ih _ hc').major _ _ _ (rn_cg K ht tk) _ g2 c m2 _ cv mI rP isK rules h3.dc hm2 skM c27 (by rw [nm u2]; exact hc)) fun s4 g4 mj M h4 u4 j1 j2 j3 j4 => ?_
  obtain ⟨h4, hM⟩ := nxt K ht tk hM h4
  have u4 := u2.trans u4
  have hMl : LeavesSub M E := LeavesSub.trans' j3 lvM
  clear h3 hm2 u2
  refine wp_popS (wp_callN h4.clk (fun _ => sc_hd_wp K.hY h4.dec j1) ?_)
  rintro _ _ - ⟨rfl, mh, rfl, hmh⟩
  have h4 := h4.dec.sf
  have hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s4.dec.mem g4 := hM
  revert h4 hM; generalize s4.dec = s5; intro h4 hM
  obtain ⟨tg, _, _, _, rr, t1, -, -, -, r1, -⟩ := h4.inv.dec hC hmh
  refine wp_ev r1 (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 h4 hM))) fun q => wp_pure ?_)))
  obtain rfl : tg = 3 := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  obtain ⟨k0, usj, hMc⟩ : ∃ k usj, M.getAppFn = .const k usj := by
    generalize M.getAppFn = F at rr; cases rr; exact ⟨_, _, rfl⟩
  clear rr r1 t1 q
  rw [hMc] at hmh
  delta run_54
  obtain ⟨-, cj, _, r1, -, cj27, -, -, ek, -⟩ := h4.inv.rdConst hC hmh
  subst ek
  obtain ⟨w, hw⟩ := row _ _ h4.inv cj cj27
  refine wp_ev r1 (wp_ev hw.ix (wp_ev hw.kd (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 h4 hM))) fun q => wp_pure ?_)))))
  obtain ⟨cvj, cnP, cnF, TN, hcj⟩ := kind_ctor ((nw_iff (b := 5) (by have := kind_lt (p.env.find? (g4.A.name cj)); omega) (by decide)).1 (Classical.not_not.1 q))
  clear q r1
  obtain ⟨nP32, nF32, ti, rcp, -, rti, ti27, eti⟩ := hw.ctor _ _ _ _ hcj
  -- its rule
  delta run_53
  obtain ⟨w', hw'⟩ := row _ _ h4.inv c c27
  have hc4 : p.env.find? (g4.A.name c) = some (.recInfo cv mI rP isK rules) := by rw [nm u4]; exact hc
  obtain ⟨-, -, -, rrp, rru, rnr, rlt, rrl⟩ := hw'.recu _ _ _ _ _ hc4
  generalize hr0 : Rl c = r0 at rru rlt rrl
  refine wp_ev hw'.ix (wp_ev rru (wp_ev hw'.ix (wp_ev rnr ?_)))
  clear hw hw' rcp rti rrp rru rnr rrl w w'
  have fin : ∀ {s6 : St σ} (k : Nat) (rl : RecRule), At p (Rn m0 g0 (t + 65536) d s6.mem g4) φ N s6 g4 → Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s6.mem g4 → rules[k]? = some rl → rules.find? (fun r => r.ctor == g4.A.name cj) = some rl →
      wp (run_52 p.C [1, nw (r0 + rules.length), nw (r0 + k), nw cj, nw mh, nw mj, nw m2, nw sp + nw mI <<< (3 : Nat), nw mI, a0, nw c, a2, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (popQ (fun vs => vs.tail.tail.tail) (popQ List.tail (popQ List.tail (popQ List.tail (popQ (fun vs => vs.tail.tail) (popQ List.tail Q)))))) X s6 := by
    intro s6 k rl h6 hM hk hfind
    have hrl : ∀ m g', Inv p m g' → g'.A.name = g4.A.name → RlR p m g' (r0 + k) rP rl := fun m g' h1 h2 => by
      obtain ⟨w, hw⟩ := row _ _ h1 c c27
      obtain ⟨-, -, -, -, -, -, -, h⟩ := hw.recu _ _ _ _ _ (by rw [h2]; exact hc4)
      have := h k rl hk; rwa [hr0] at this
    delta run_52
    refine wp_seqS (wp_neg (show ¬ (1 : W) = 0 by decide) (wp_pure ?_))
    delta run_51
    obtain ⟨w, hw⟩ := row _ _ h6.inv cj cj27
    obtain ⟨w', hw'⟩ := row _ _ h6.inv c c27
    obtain ⟨-, -, _, rcp, -⟩ := hw.ctor _ _ _ _ hcj
    obtain ⟨-, -, -, rrp, -⟩ := hw'.recu _ _ _ _ _ hc4
    obtain ⟨rnf, nf32⟩ := (hrl _ _ h6.inv rfl).nf
    refine wp_ev hw.ix (wp_ev rcp (wp_ev rnf (wp_ev hw'.ix (wp_ev rrp (wp_popS (wp_seqS (wp_callN h6.clk (fun _ => sc_nargs_wp K.hY h6.dec j1) ?_)))))))
    rintro _ s7 - ⟨rfl, al, am, h7⟩
    have hM7 : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s7.mem g4 := by rw [am]; exact hM
    have h7 := h7.sf
    refine wp_ite (fun _ => wp_pure (hB _ _ _ _ _ (run0 h7 hM7))) fun q => wp_pure ?_
    have mj32 := h7.inv.rows.lt32 j1
    have hMa : M.getAppArgs.length = cnP + rl.nfields := by
      have q : nw M.getAppArgs.length = nw cnP + nw rl.nfields := Classical.not_not.1 q
      rw [nw_add] at q
      exact (nw_iff (by omega) (by omega)).1 q
    clear q h6 hM am al hw hw' rcp rrp rnf w w'
    delta run_50
    obtain ⟨w, hw⟩ := row _ _ h7.inv c c27
    obtain ⟨_, _, _, _, g1', g2', -⟩ := hw.gen _ hc4
    obtain ⟨-, _, ls, -, r2, -, l1, l2, -, eus⟩ := h7.inv.rdConst hC hM7.dx
    refine wp_ev hw.ix (wp_ev g1' (wp_ev r2 (wp_nx (rn_clo K ht tk) h7 (K.hS.im X _ _ _ ls _ K.hY h7.dec.inv (K.hφ.same h7.dec.ffi) g2' l1) ?_)))
    rintro _ s8 g8 h8 u8 ⟨i, rfl, i1, i2⟩
    obtain ⟨h8, hM8⟩ := nxt K ht tk hM7 h8
    have n8 : g8.A.name = g4.A.name := u8.A.name
    have c8 : g8.A.name c = g.A.name c := nm (u4.trans u8)
    clear h7 hM7 hw g1' g2' r2 w
    obtain ⟨w, hw⟩ := row _ _ h8.inv c c27
    have hc8 : p.env.find? (g8.A.name c) = some (.recInfo cv mI rP isK rules) := by rw [n8]; exact hc4
    have hcj8 : p.env.find? (g8.A.name cj) = some (.ctorInfo cvj cnP cnF TN) := by rw [n8]; exact hcj
    obtain ⟨fl, f1, -, f2, -⟩ := hw.fl
    refine wp_ev hw.ix (wp_ev f1 (wp_popS (wp_seqS ?_)))
    -- with or without certificates
    have nzd : ∀ nz : W, (nz ≠ 0 → CaseOk p.env isK TN (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take mI) rP).1 false) →
        wp (run_49 p.C [nz, nw i, nw rP, nw rl.nfields, nw cnP, 1, nw (r0 + rules.length), nw (r0 + k), nw cj, nw mh, nw mj, nw m2, nw sp + nw mI <<< (3 : Nat), nw mI, a0, nw c, a2, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (popQ (fun vs => vs.tail.tail) (popQ (fun vs => vs.tail.tail.tail) (popQ (fun vs => vs.tail.tail.tail) (popQ List.tail (popQ List.tail (popQ List.tail (popQ (fun vs => vs.tail.tail) (popQ List.tail Q)))))))) X s8 := fun nz hnz => by
      refine rec_certs K ih ht tk hE (rules := rules) (cv := cv) (cvj := cvj) (usj := usj) (M := M) (rl := rl) (isK := isK) (TN := TN) (cnF := cnF) h8 (by rw [c8]; exact hM8) hmi c27 hc8 (List.mem_of_getElem? hk) cj27 hcj8 nP32 i1 (i2.trans (by rw [eus]; rfl)) hu
        (fun m g' h1 h2 => hrl m g' h1 (h2.trans n8)) (u8.D _ _ j1) j4 hMl hMa (by rw [n8]; exact u8.D _ _ hmh) hz hnz _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b14 b15 b16 vs s' h => hB b14 b15 b16 vs s' h) fun s9 g9 h9 hM9 u9 hcp => ?_
      have n9 : g9.A.name = g4.A.name := u9.A.name.trans n8
      have c9 : g9.A.name c = g8.A.name c := by rw [u9.A.name]
      refine rec_end K ht tk (lps := cv.levelParams) (us := us) (rl := rl) (M := M) h9 (by rw [c9]; exact hM9) hmi hrP (Nat.lt_of_lt_of_le i1 u9.A.nin) ((u9.A.inst i i1).trans (i2.trans (by rw [eus]; rfl))) hu (fun m g' h1 h2 => hrl m g' h1 (h2.trans n9)) (u9.D _ _ (u8.D _ _ j1)) j4 hMl hMa ?_ hz _ _ _ _ _ _ _ _ _ _
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b14 b15 b16 vs s' h => hQ b14 b15 b16 vs s' h) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b14 b15 b16 vs s' h => hN b14 b15 b16 vs s' h
      rw [c9]
      exact iota_rd hc8 hmi hrP hu j2 hMc hcj hfind hMa hpp hcp
    have no : ∀ {nz : W}, nz = 0 → (nz ≠ 0 → CaseOk p.env isK TN (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take mI) rP).1 false) := fun h h' => absurd h h'
    refine wp_ite (fun q => ?_) fun q => wp_pure (nzd _ fun _ => ?_)
    rotate_left
    · refine .inr (.inl ?_)
      have : isK = true := by
        cases h : isK with
        | true => rfl
        | false => exact absurd ((f2 _ _ _ _ _ hc8).2 h) q
      unfold iotaNoCert; rw [this]; rfl
    obtain ⟨w', hw'⟩ := row _ _ h8.inv cj cj27
    obtain ⟨-, -, ti, -, -, rti, ti27, eti⟩ := hw'.ctor _ _ _ _ hcj8
    obtain ⟨wi, hwi⟩ := row _ _ h8.inv ti ti27
    refine wp_ev hw'.ix (wp_ev rti (wp_ev hwi.ix (wp_ev hwi.kd (wp_ite (fun q2 => ?_) fun _ => wp_pure (nzd _ (no q))))))
    obtain ⟨cvT, caps, hind⟩ := kind_ind ((nw_iff (b := 4) (by have := kind_lt (p.env.find? (g8.A.name ti)); omega) (by decide)).1 q2)
    obtain ⟨fi, f1', -, -, f3⟩ := hwi.fl
    refine wp_ev hwi.ix (wp_ev f1' (wp_ite (fun _ => wp_pure (nzd _ (no q))) fun q3 => ?_))
    have hnv : caps.neverZero = true := by
      cases h : caps.neverZero with
      | true => rfl
      | false => exact absurd ((f3 _ _ hind).1.2 h) q3
    obtain ⟨_, _, _, _, -, gj2, gj3, -⟩ := hw'.gen _ hcj8
    obtain ⟨_, _, _, _, -, gi2, gi3, -⟩ := hwi.gen _ hind
    obtain ⟨f, lr, _, rf, f33, rl2, -, rlm⟩ := (hrl _ _ h8.inv n8).fire
    have len29 : ∀ {q ps}, Lvl.NmL p.C s8.mem g8.A q ps → ps.length < 2 ^ 28 := fun h => by
      obtain ⟨_, -, -, h3, -⟩ := K.hT.ln _ _ h8.inv _ _ h; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h3
    have gi2 : cvT.levelParams.length < 2 ^ 28 := len29 gi2
    have gj2 : cvj.levelParams.length < 2 ^ 28 := len29 gj2
    -- as many levels as the family has
    have last : ∀ k2 : Nat, k2 < 2 ^ 28 → k2 = (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take mI) rP).1.length →
        wp (run_34 p.C [nw k2, nw ti, fl &&& 8, nw i, nw rP, nw rl.nfields, nw cnP, 1, nw (r0 + rules.length), nw (r0 + k), nw cj, nw mh, nw mj, nw m2, nw sp + nw mI <<< (3 : Nat), nw mI, a0, nw c, a2, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want]) (popQ (fun vs => vs.tail.tail) (seqQ (run_49 p.C) (popQ (fun vs => vs.tail.tail) (popQ (fun vs => vs.tail.tail.tail) (popQ (fun vs => vs.tail.tail.tail) (popQ List.tail (popQ List.tail (popQ List.tail (popQ (fun vs => vs.tail.tail) (popQ List.tail Q)))))))) X)) X s8 := by
      intro k2 k29 hk2
      delta run_34
      refine wp_ev hwi.ix (wp_ev gi3 (wp_pure (nzd _ fun h => ?_)))
      have h : nw k2 = nw cvT.levelParams.length := Classical.byContradiction fun c => h (ite_eq_right c)
      rw [nw_iff (by omega) (by omega)] at h
      refine .inr (.inl ?_)
      unfold iotaNoCert ctorFamily
      rw [← eti, hind]; dsimp only
      rw [hnv, ← hk2, h]; simp
    refine wp_ev hw'.ix (wp_ev gj3 (wp_ev rf (wp_popS (wp_seqS (wp_ite (fun q4 => wp_pure (last _ gj2 ?_)) fun q4 => ?_)))))
    · have q4 : f = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 q4
      unfold recFireComparands
      cases h : rl.fire with
      | plain => dsimp only; rw [List.length_map]; rfl
      | nested lvls pins => rw [h] at rlm; exact absurd (q4.symm.trans rlm.1) (by decide)
      | levels lvls => rw [h] at rlm; exact absurd (q4.symm.trans rlm.1) (by decide)
    · have lx : lr < g8.A.nls ∧ (g8.A.lvls lr).length = (recFireComparands rl cnP cv.levelParams us cvj.levelParams (as.take mI) rP).1.length := by
        unfold recFireComparands
        cases h : rl.fire with
        | plain => rw [h] at rlm; exact absurd (congrArg nw rlm) q4
        | nested lvls pins => rw [h] at rlm; exact ⟨rlm.2.1, by dsimp only; rw [List.length_map, rlm.2.2.1]⟩
        | levels lvls => rw [h] at rlm; exact ⟨rlm.2.1, by dsimp only; rw [List.length_map, rlm.2.2]⟩
      obtain ⟨L1, L2⟩ := K.hT.ll _ _ h8.inv lr lx.1
      exact wp_ev rl2 (wp_ev L1 (wp_pure (last _ (by omega) lx.2)))
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ k, k ≤ rules.length ∧ vs = [0, nw (r0 + rules.length), nw (r0 + k), nw cj, nw mh, nw mj, nw m2, nw sp + nw mI <<< (3 : Nat), nw mI, a0, nw c, a2, 0, nw x, z, nw d.hi, nw top, nw sp, nw (t + 16384), nw t, nw t, e, dl, want] ∧ At p (Rn m0 g0 (t + 65536) d s'.mem g4) φ N s' g4 ∧
    Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s'.mem g4 ∧ ∀ j, j < k → ∀ rl, rules[j]? = some rl → rl.ctor ≠ g4.A.name cj) ?_ ⟨0, Nat.zero_le _, ?_, h4, hM, fun _ h => absurd h (Nat.not_lt_zero _)⟩))
  rotate_left
  · show 0 :: (nw r0 + nw rules.length) :: _ = _
    rw [nw_add]; rfl
  clear h4 hM
  rintro _ s6 ⟨k, k1, rfl, h6, hM, hno⟩
  refine ⟨if nw (r0 + k) < nw (r0 + rules.length) then 1 else 0, rfl, fun _ => ?_, fun q => ?_⟩
  · delta run_52
    exact wp_seqS (wp_pos rfl (wp_pure (hB _ _ _ _ _ (run0 h6 hM))))
  have q : nw (r0 + k) < nw (r0 + rules.length) := Classical.byContradiction fun c => q (ite_eq_right c)
  rw [nw_lt (by omega) (by omega)] at q
  have h6 := h6.dec.sf
  have hM : Mst p E t d 0 x top sp n v NM.Inst.id (.const (g.A.name c) us) as s6.dec.mem g4 := hM
  revert h6 hM; generalize s6.dec = s7; intro h6 hM
  have kl : k < rules.length := by omega
  have hk : rules[k]? = some rules[k] := List.getElem?_eq_getElem kl
  obtain ⟨w, hw⟩ := row _ _ h6.inv c c27
  obtain ⟨-, -, -, -, -, -, -, rrl⟩ := hw.recu _ _ _ _ _ hc4
  have rk := rrl k _ hk
  rw [hr0] at rk
  obtain ⟨cc, cr, cc27, ecc⟩ := rk.ctor
  delta run_33
  refine wp_ev cr (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_))
  · have q : nw cc = nw cj := q
    obtain rfl := (nw_iff (by omega) (by omega)).1 q
    refine fin k _ h6 hM hk ?_
    refine List.find?_eq_some_iff_getElem.2 ⟨by rw [ecc]; exact beq_self_eq_true _, k, kl, rfl, fun j hj => ?_⟩
    have := hno j hj _ (List.getElem?_eq_getElem (by omega))
    simpa using this
  · delta run_32
    refine wp_pure ⟨k + 1, by omega, ?_, h6, hM, fun j hj rl hrl => ?_⟩
    · show 0 :: _ :: (nw (r0 + k) + 1) :: _ = _
      rw [show (nw (r0 + k) + 1 : W) = nw (r0 + (k + 1)) from nw_add _ 1]
    · by_cases c : j = k
      · subst c; rw [hk] at hrl; obtain rfl := Option.some.inj hrl
        intro h
        exact q (congrArg nw (K.hT.inj _ _ h6.inv _ _ cc27 cj27 (ecc.trans h)))
      · exact hno j (by omega) rl hrl
end

end ConPanqueque.Lift.Sh
