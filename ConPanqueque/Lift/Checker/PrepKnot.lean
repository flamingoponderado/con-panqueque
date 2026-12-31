import ConPanqueque.Lift.Checker.Prepare

/-!
# the recursion with `prepare_major`

`CtIn.mj`: the facts the rescues read follow from the table of constants and the store of level lists.  **`whnf_knot6`**: what is left of the recursion
are the literals, `iota_certs`, and the functions of inference and conversion that the rescues call.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps Atoms K LitOps whnf2 whnfCore2 prepareMajor2)

variable {σ : Type}

theorem map_name_inj {a : Atoms} (hi : ∀ i j, a.name i = a.name j → i = j) : ∀ {l l' : List Nat}, l.map a.name = l'.map a.name → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, y :: l', h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [hi x y h.1, map_name_inj hi h.2]

/-- **Equal lists of names have the same id**, and the same id is the same list. -/
theorem NmL.iff {C : Ctx} {m : W → W} {a : Atoms} {p p' : Nat} {ps ps' : List ConLeche.Name} (h : NmL C m a p ps) (h' : NmL C m a p' ps') (hr : Reps C m a) :
    p = p' ↔ ps = ps' := by
  obtain ⟨r, P, hP, h26, L1, -⟩ := hr.ls
  have view : ∀ {q : Nat} {qs : List ConLeche.Name}, NmL C m a q qs → qs = (r q).l.map a.name ∧ (0 < q → (r q).nm = true) := by
    rintro q qs ⟨h1, h2⟩
    have hrow := L1.rows q h1
    have hroom := L1.room q h1
    rcases h2 with ⟨rfl, rfl⟩ | ⟨-, k, g1, g2, g3, -, g4⟩
    · rw [L1.r0.2]; exact ⟨rfl, fun q => absurd q (Nat.lt_irrefl _)⟩
    · obtain rfl : k = r q := g1.uniq hrow (by omega) g2 (by omega)
      exact ⟨g4, fun _ => g3⟩
  obtain ⟨e1, e2⟩ := view h
  obtain ⟨e1', e2'⟩ := view h'
  refine ⟨fun e => by rw [e1, e1', e], fun e => ?_⟩
  have el : (r p).l = (r p').l := map_name_inj hr.lv.name (by rw [← e1, ← e1', e])
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · rcases Nat.eq_zero_or_pos p' with rfl | p0'
    · rfl
    · exact absurd (el.symm.trans L1.r0.2) (L1.ne p' p0' h'.1)
  · rcases Nat.eq_zero_or_pos p' with rfl | p0'
    · exact absurd (el.trans L1.r0.2) (L1.ne p p0 h.1)
    · exact L1.dis p p' h.1 h'.1 (by rw [e2 p0, e2' p0']) el

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {Sx : Nat → NM.L2.Steps} {Sb : Nat → NM.L2.Sub} {O : Nat × Nat → NM.L2.Orc6} {cmp : NM.L2.LvlCmp} {li : LitOps}
  {Pm : Nat × Nat → Nat → Nat → K Nat} {Ce : Nat × Nat → NM.L2.RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}

theorem CtIn.mj (h : CtIn hctx hD hX slot S Lp Rl T nn) : MjRd (lvlSvc hctx hD hX slot S) T nn where
  name ty b s I fs hp := hp.rep.1.lv.name
  nil ty b s I fs ls hp hls := by
    obtain ⟨r, P, -, -, L1, -⟩ := hp.rep.1.ls
    have h0 : fs.atoms.lvls 0 = [] := by
      rcases L1.den 0 L1.pos with ⟨-, -, e⟩ | ⟨e, -⟩
      · rw [e, L1.r0.2]; rfl
      · rw [L1.r0.1] at e; exact nomatch e
    exact ⟨fun e => L1.inj ls 0 hls L1.pos (e.trans h0.symm), fun e => by rw [e]; exact h0⟩
  row ty b s I fs c hp hc := by
    obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
    obtain ⟨fl, f1, f2, f3⟩ := q.flags
    refine ⟨w, fl, w1, q.nlps.1, q.nlps.2, f1, f2, f3, fun hk => ?_⟩
    obtain ⟨⟨fl', g1, -, g2⟩, -⟩ := q.ind hk
    obtain rfl : fl = fl' := Option.some.inj (f1.symm.trans g1)
    exact g2
  lps ty b s I fs c c' hp hc hc' := by
    obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
    obtain ⟨w', w1', q'⟩ := h ty _ _ _ _ hp.tab c' hc'
    have n1 := hp.rep.2.1 _ _ q.lps.2
    have n2 := hp.rep.2.1 _ _ q'.lps.2
    have h26 := hp.rep.1.n26
    refine ⟨w, w', nw (Lp c), nw (Lp c'), w1, w1', q.lps.1, q'.lps.1, ?_⟩
    rw [← NmL.iff n1 n2 hp.rep.1]
    exact ⟨fun e => nw_inj (by have := n1.1; omega) (by have := n2.1; omega) e, fun e => by rw [e]⟩

/-- **The recursion with `iota_case3` and `prepare_major`.** -/
theorem whnf_knot6 {M : Nat} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 (lvlOps slot) (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 (lvlOps slot) (lvlInst slot) k)
    (hSb : ∀ i : Nat × Nat, (Sb i.1).iota (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) =
      NM.L2.iota2 (lvlOps slot) (lvlInst slot) i.1 (O i) (Pm i) (Ce i))
    (hO : ∀ isk c ls fs r fs', Runs (fun i => NM.L2.case3_2 (lvlOps slot) (lvlInst slot) cmp i.1 (whnf2 (lvlOps slot) (Sx i.1) i.2) isk c ls) fs r fs' →
      Runs (fun i => (O i).case3 isk c ls) fs r fs')
    (hPm : ∀ i c v, Pm i c v = prepareMajor2 li (O i) (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) c v)
    (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hSu' : SuccRd (lvlSvc hctx hD hX slot S) T nn)
    (hLc : LitCtorAt (lvlSvc hctx hD hX slot S) T li nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T Sb nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N →
      InferAt (lvlSvc hctx hD hX slot S) T O nn N ∧ ConvAt (lvlSvc hctx hD hX slot S) T O nn N ∧ PrfAt (lvlSvc hctx hD hX slot S) T O nn N ∧
      MajPrfAt (lvlSvc hctx hD hX slot S) T O nn N ∧ CertsAt (lvlSvc hctx hD hX slot S) T Ce nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N → LitAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WfAt (lvlSvc hctx hD hX slot S) T Sx nn N → WgAt (lvlSvc hctx hD hX slot S) T Sx nn N → MwAt (lvlSvc hctx hD hX slot S) T Sx nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧ WfAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T Sx nn N :=
  whnf_knot5 hcmp hX1 hV hSx hSp hSu hSd hSb hO hT hLit (fun N hN h1 h2 =>
    have ⟨i1, i2, i3, i4, i5⟩ := hI N hN h1 h2
    ⟨prepAt_of hctx (lvlOps_ok slot) hV (fun _ _ _ N => eval_lvl hctx hD hX slot S N) hT.rd hT.recu hT.ctor hT.mj hSu' hLc h1 h2 i1 i2 i3 i4
      (Wh := fun i => whnf2 (lvlOps slot) (Sx i.1) i.2) (fun _ _ => rfl) hPm, i5⟩) hLi hMw
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.CtIn.mj
#print axioms ConPanqueque.Lift.Stores.whnf_knot6
