import ConPanqueque.Lift.Trial.FastCls
import ConPanqueque.Lift.Trial.NfEng

/-!
# Trial: the class readers at the proved level service

**`fastAt_of`**: `FastAt`, what the reducer assumes of `fast_class`, from the contract of the two caches (`ClsIn`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4 pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms State M fastRd fast2 VOK K LitOps LvlOps)

variable {σ : Type}

theorem Reps.hc {C : Ctx} {m : W → W} {a : Atoms} (h : Reps C m a) : HC a := by
  obtain ⟨r, P, -, -, hL, hI⟩ := h.ls
  obtain ⟨f, -, -, h3⟩ := h.mi
  have h0 : ∀ i, 0 < i → i < a.nin → a.inst i ≠ a.inst 0 := fun i i0 hi e => by
    obtain ⟨p, u, -, -, hp, -, p1, -, p2⟩ := hI.rows i i0 hi
    rw [p2, hI.id] at e
    have e := (NM.Inst.mk.inj e).1
    have e := List.map_eq_nil_iff.mp e
    rcases Nat.eq_zero_or_pos p with rfl | p0
    · rw [hL.r0.1] at p1; exact nomatch p1
    · exact hL.ne p p0 hp e
  refine ⟨h.lv.ok, hL.inj, fun i j hi hj e => ?_, hI.pos, hI.id⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rcases Nat.eq_zero_or_pos j with rfl | j0
    · rfl
    · exact absurd e.symm (h0 j j0 hj)
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · exact absurd e (h0 i i0 hi)
  obtain ⟨p, u, a1, a2, a3, a4, a5, a6, a7⟩ := hI.rows i i0 hi
  obtain ⟨p', u', b1, b2, b3, b4, b5, b6, b7⟩ := hI.rows j j0 hj
  rw [a7, b7] at e
  obtain ⟨e1, e2⟩ := NM.Inst.mk.inj e
  obtain rfl : u = u' := hL.inj _ _ a4 b4 e2
  obtain rfl : p = p' := hL.dis _ _ a3 b3 (a5.trans b5.symm) ((List.map_inj_right fun x y q => h.lv.name x y q).mp e1)
  obtain ⟨p1, u1, ⟨c1, c2⟩, c3, c4, c5⟩ := h3 i i0 hi
  obtain ⟨p2, u2, ⟨d1, d2⟩, d3, d4, d5⟩ := h3 j j0 hj
  have n26 := hL.cap
  have l1 : ∀ {x y : Nat}, x < a.nls → y < a.nls → some (nw x) = some (nw y) → x = y := fun hx hy e => nw_inj (by omega) (by omega) (Option.some.inj e)
  obtain rfl := l1 c3 a3 (c1.symm.trans a1)
  obtain rfl := l1 c4 a4 (c2.symm.trans a2)
  obtain rfl := l1 d3 b3 (d1.symm.trans b1)
  obtain rfl := l1 d4 b4 (d2.symm.trans b2)
  have hn := hI.cap
  exact nw_inj (by omega) (by omega) (c5.symm.trans d5)

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s}
  {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

theorem hcAt_lvl : HcAt (lvlSvc hctx hD hX slot S) := fun _ _ h => Reps.hc h.1

theorem zclAt_lvl (hcmp : cmp.OK) : ZclAt (lvlSvc hctx hD hX slot S) cmp := fun m a l h hl => by
  obtain ⟨fl, f1, f2, -, f3⟩ := h.1.lv.flags hl
  refine ⟨fl, f1, ?_⟩
  rw [hcmp.zero _ _ hl]
  have e : ∀ x : W, x.toNat < 4 → (x &&& 2 = 2 → 2 - (x >>> (1 : Nat) &&& 1) = 1) ∧ (x &&& 2 = 0 → 2 - (x >>> (1 : Nat) &&& 1) = 2) := fun x hx => by
    obtain ⟨n, hn, rfl⟩ : ∃ n, n < 4 ∧ x = nw n := ⟨x.toNat, hx, by simp [nw]⟩
    rcases n with _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · omega
  unfold bitZ at f3
  by_cases q : ConLeche.Level.isEquiv (a.lvl l) .zero = true
  · rw [ite_eq_left q] at f3; rw [q]; exact (e fl f2).1 f3
  · rw [ite_eq_right q] at f3; rw [Bool.eq_false_iff.mpr q]; exact (e fl f2).2 f3

theorem CtIn.genRd (h : CtIn hctx hD hX slot S Lp Rl T nn) : GenRd (lvlSvc hctx hD hX slot S) T nn (InstP C) := fun ty b s I fs c hp hc hk => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  obtain ⟨t1, t2, t3, t4⟩ := q.gen hk
  exact ⟨w, Lp c, w1, q.nlps.1, q.nlps.2, q.lps.1, fun ls hls => ⟨hp.rep.2.1 _ _ q.lps.2, hls⟩, t1, t2, t3, t4⟩

theorem CtIn.bodRd (h : CtIn hctx hD hX slot S Lp Rl T nn) : BodRd (lvlSvc hctx hD hX slot S) T nn := fun ty b s I fs c hp hc => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  obtain ⟨fl, f1, f2, -⟩ := q.flags
  refine ⟨w, fl, w1, f1, f2, fun tc np nf nl e => ?_⟩
  obtain ⟨-, -, t3, -, -, t6, -⟩ := q.tbl tc np nf nl e
  obtain ⟨off, b1, b2, b3, b4⟩ := q.bod (by rw [e]; exact fun e => nomatch e)
  exact ⟨t3, t6, off, b1, b2, b3, b4⟩

/-- The arities of the constants are those of their types, in the tables. -/
def ArIn (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) : Prop := ∀ ty m φ I fs, T.J ty m φ I fs → ArOK fs

variable {li : LitOps} {lo : LvlOps}

/-- The reader of the tower: none at no fuel. -/
def towRd (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (i : Nat × Nat) (v : Nat) : K (Option Bool) :=
  match i.1 with
  | 0 => K.fail .fuel
  | _ + 1 => fastRd ops io cmp v

/-- **`fast_class` meets its contract.** -/
theorem fastAt_of (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn)
    (hA : ArIn T) (hC : ClsIn (lvlSvc hctx hD hX slot S) T nn (lvlInst slot) cmp) (N : Nat) :
    FastAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N := by
  have ct : ∀ (i : Nat × Nat) (v : Nat), ∃ ct : K Bool, (towO (lvlOps slot) (lvlInst slot) li lo cmp i).isProof v =
      towRd (lvlOps slot) (lvlInst slot) cmp i v >>= fun c => match c with | some r => pure r | none => ct := fun (k, n) v => by
    cases k with
    | zero => exact ⟨K.fail .fuel, rfl⟩
    | succ j => exact ⟨_, rfl⟩
  refine ⟨towRd (lvlOps slot) (lvlInst slot) cmp, fun i v => Classical.choose (ct i v), fun i v => Classical.choose_spec (ct i v), fun ty b s I fs v hc h hv => ?_⟩
  · have ho := lvlOps_stb slot
    refine ((fstAt hctx (lvlOps_ok slot) (lvlInst_ok slot) ho hcmp hV hcAt_lvl (zclAt_lvl hcmp) (neverAt_lvl hctx hD hX slot S) hT.rd hT.genRd hT.bodRd
      (instAt_lvl hctx hD hX hX1 slot S _) hC N).1 ty b s I fs v hc h (hA _ _ _ _ _ h.tab) hv).imp (fun x s' q => ?_) fun _ _ _ q => q
    obtain ⟨r, fs', I', ty', ⟨q1, rfl⟩, q2⟩ := q
    have run : ∀ {t t' : State}, fast2 (lvlOps slot) (lvlInst slot) cmp (v + 1) v t = .ok (r, t') → Runs0 (fun i => towRd (lvlOps slot) (lvlInst slot) cmp i v) t r t' := fun {t t'} e =>
      (⟨1, (fun (k, n) hk _ => by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have : 1 ≤ k := hk; omega⟩
        show K.lift _ t = _
        unfold NM.L2.K.lift; rw [e])⟩)
    have e1 := q1 (v + 1) (Nat.lt_succ_self _)
    refine ⟨r, fs', I', ty', ⟨(run e1).runs, run ((fast2_stb (lvlOps_ok slot) (lvlInst_ok slot) ho hcmp (h.vd hT.genRd) (v + 1) v hv.2 r fs' e1).2 fs' (.refl fs') (hcAt_lvl _ _ q2.pre.lrep)), ?_, ?_⟩, q2⟩
    · rcases r with _ | _ | _ <;> decide
    · rcases r with _ | _ | _ <;> decide
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.Reps.hc
#print axioms ConPanqueque.Lift.Stores.fastAt_of
