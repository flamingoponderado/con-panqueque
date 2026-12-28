import ConPanqueque.Lift.Trial.IotaParts

/-!
# Trial: the levels of a constructor's parameters, for the level store in memory

`parAt_lvl` and `llAt_lvl` discharge the contracts `ParAt` and `LlAt` of `IotaParts.lean`; `lparOps_ok`: the service `lparams` made of them
meets the model's contract.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (AtomOps InstOps Atoms)
open ConLeche (Level Name)

variable {σ : Type}

theorem putLvl_basic (a : Atoms) (P : Level) : a.Ext (putLvl a P).2 ∧ (putLvl a P).1 < (putLvl a P).2.nl ∧ (putLvl a P).2.lvl (putLvl a P).1 = P ∧
    (a.Inj → (putLvl a P).2.Inj) := by
  by_cases hs : Sto a P
  · unfold putLvl
    cases hf : findLvl a P with
    | none => exact absurd hs (findLvl_none hf)
    | some i => obtain ⟨h1, h2⟩ := findLvl_some hf; exact ⟨.refl _, h1, h2, id⟩
  · rw [putLvl_new hs]
    refine ⟨(pushLvl_ext a P).ext, Nat.lt_succ_self _, ite_eq_left rfl, fun h => { h with lvl := fun i j hi hj e => ?_ }⟩
    dsimp only at hi hj e
    split at e <;> split at e
    · omega
    · exact absurd ⟨j, by omega, e.symm⟩ hs
    · exact absurd ⟨i, by omega, e⟩ hs
    · exact h.lvl i j (by omega) (by omega) e

theorem putLvls_inj {a : Atoms} (h : a.Inj) (P : List Level) : (putLvls a P).2.Inj := by
  unfold putLvls
  cases hf : findLvls a P with
  | some i => exact h
  | none =>
    refine { h with lvls := fun i j hi hj e => ?_ }
    have hn := findLvls_none hf
    dsimp only at hi hj e
    split at e <;> split at e
    · omega
    · exact absurd e.symm (hn j (by omega))
    · exact absurd e (hn i (by omega))
    · exact h.lvls i j (by omega) (by omega) e

theorem lparGo_ok {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {a0 : Atoms} {i : Nat} : ∀ (ps : List Name) (a : Atoms) (acc xs : List Nat) (a' : Atoms),
    a0.Ext a → i < a0.nin → (∀ x ∈ acc, x < a.nl) → lparGo ops i ps a acc = .ok (xs, a') → a.Ext a' ∧ (∀ x ∈ xs, x < a'.nl) ∧
      xs.map a'.lvl = acc.map a.lvl ++ ps.map (fun p => Level.subst (a0.inst i).ps (a0.inst i).us (.param p)) ∧ (a.Inj → a'.Inj)
  | [], a, acc, xs, a', _, _, ha, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨.refl _, ha, by simp, id⟩
  | p :: ps, a, acc, xs, a', hx, hi, ha, h => by
    obtain ⟨p1, p2, p3, p4⟩ := putLvl_basic a (.param p)
    rw [lparGo] at h
    have hi1 : i < (putLvl a (.param p)).2.nin := Nat.lt_of_lt_of_le hi (Ext_trans hx p1).nin
    split at h
    · rename_i x a2 hl
      obtain ⟨q1, q2, q3⟩ := hops.linst _ _ _ _ _ p2 hi1 hl
      have e12 := Ext_trans p1 q1
      obtain ⟨r1, r2, r3, r4⟩ := lparGo_ok hops hk ps a2 (acc ++ [x]) xs a' (Ext_trans hx e12) hi (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact Nat.lt_of_lt_of_le (ha y hy) e12.nl
        · obtain rfl := List.mem_singleton.mp hy; exact q2) h
      refine ⟨Ext_trans e12 r1, r2, ?_, fun q => r4 (hk.linst _ _ _ _ _ (p4 q) hl)⟩
      rw [r3, List.map_append, List.map_congr_left fun y hy => e12.lvl y (ha y hy), List.append_assoc]
      congr 1
      show a2.lvl x :: _ = _ :: _
      rw [q3, p3, (Ext_trans hx p1).inst i hi]; rfl
    · exact nomatch h

/-- **The service `lparams`** meets its contract. -/
theorem lparOps_ok {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) (a a' : Atoms) (ps : List Name) (i l : Nat) (hi : i < a.nin)
    (h : lparOps ops a ps i = .ok (l, a')) :
    a.Ext a' ∧ l < a'.nls ∧ a'.lvls l = ps.map (fun p => Level.subst (a.inst i).ps (a.inst i).us (.param p)) ∧ (a.Inj → a'.Inj) := by
  unfold lparOps at h
  split at h
  · rename_i xs a1 hg
    obtain ⟨r1, -, r3, r4⟩ := lparGo_ok hops hk ps a [] xs a1 (.refl _) hi (fun _ hx => nomatch hx) hg
    have h := Except.ok.inj h
    obtain ⟨s1, s2, s3, -, -⟩ := putLvls_spec a1 (xs.map a1.lvl)
    have hj := fun q => putLvls_inj (r4 q) (xs.map a1.lvl)
    rw [h] at s1 s2 s3 hj
    exact ⟨Ext_trans r1 s1, s2, s3.trans r3, hj⟩
  · exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem parAt_lvl (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) : ParAt (lvlSvc hctx hD hX slot S) := by
  intro s a y hr hy hf
  have hS : RepsN C S s.mem a := hr
  have hr : Reps C s.mem a := hS.1
  refine (lv_mk_wp (t := 4) (x := y) (y := 0) hD hX hr.lv hf (.inr (.inr (.inr ⟨rfl, rfl, hy, rfl⟩)))).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, j, a', e2, rfl, e3, e4⟩
  obtain ⟨-, p2, -, -⟩ := putLvl_basic a (.param (a.name y))
  have px := (putLvl_spec hr.lv.ok (L := .param (a.name y)) trivial).ext
  rw [e2] at p2 px
  have px : LExt a a' := px
  refine ⟨e1, j, a', e2, rfl, px.ext, p2, hS.next ⟨e3, hr.ls.frame hD px fun q c => e4 q fun d => d.sep.1 c, hr.ml.frame hD px.ext fun q c => e4 q (LiT.sep c).2.1,
    hr.mls.frame hD px.ext fun q c => e4 q fun d => d.sep.2.2 c, hr.mi.frame hD hr.ls.nin px.nin px.ext.nls fun q c => e4 q fun d => ?_⟩ px.ext (fun q c => e4 q fun d => d.sep.1 c.ls)
    (hS.2.2.frame hD.reg px.lit px.litR fun q c => e4 q fun d => LvA.nlt (.inl (.inl d)) c), fun q hq => e4 q fun c => hq (.inl (.inl (.inl c)))⟩
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nINST.d.toNat = 68719480960 := rfl
  have e4 : nINST.p.toNat = 163208757248 := rfl
  unfold IOwn T64.Own at c; unfold LvOwn T64.Own at d; omega

/-- `ll_mk` at a list anywhere above the lists' store. -/
theorem ll_at_wp (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {S : SPar} {s : St σ} {a : Atoms} {p : W} {xs : List Nat} (hS : RepsN C S s.mem a) (hf : DropOk s.ffi relName) (hp : ArgsAt C s.mem p (xs.map nw))
    (hxs : ∀ x ∈ xs, x < a.nl ∧ x < 2 ^ 32) (hlen : xs.length < 2 ^ 28) (p1 : 94489280512 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712) :
    wp (Nm.l_ll_mk C p (nw xs.length) 0) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ j a', putLvls a (xs.map a.lvl) = (j, a') ∧ x = nw j ∧ j < 2 ^ 32 ∧ a.Ext a' ∧
      j < a'.nls ∧ RepsN C S s'.mem a' ∧ ∀ q, ¬ AtA q → s'.mem q = s.mem q) X s := by
  have hr : Reps C s.mem a := hS.1
  obtain ⟨r1, P1, hP1, h26, R1, R2⟩ := hr.ls
  have lt1 : ∀ x ∈ xs, x < a.nl := fun x hx => (hxs x hx).1
  by_cases h0 : xs = []
  · subst h0
    have hV : a.lvls 0 = [] := by
      rcases R1.den 0 R1.pos with ⟨-, -, g⟩ | ⟨g, -⟩
      · rw [g, R1.r0.2]; rfl
      · rw [R1.r0.1] at g; exact absurd g (by decide)
    unfold Nm.l_ll_mk
    show wp (Nm.s_ll_mk C _ _ _).1 _ _ _
    dsimp only [Nm.s_ll_mk]
    exact wp_ite (fun _ => wp_pure ⟨SameF.refl _, 0, a, putLvls_stored R1.inj R1.pos hV, rfl, by decide, .refl _, R1.pos, hS, fun _ _ => rfl⟩) fun q => absurd rfl q
  have hden : LsDen a (xs.map a.lvl) ⟨false, xs, P1⟩ := .inl ⟨rfl, lt1, rfl⟩
  refine (ll_mk_wp (nmf := false) hD hX R1 h26 hr.lv hf hp (List.length_pos_iff.mpr h0) hlen (fun x hx => (hxs x hx).2) ⟨by omega, p2⟩ hden
    (fun q => absurd q (by decide))).imp ?_ fun _ _ _ x => x
  rintro w s5 ⟨hf5, hfr5, hor⟩
  have lv5 : LvRep C s5.mem a := hr.lv.frame hD fun q c => hfr5 q fun d => c.sep.1 d.ls
  have ml5 : MemL C s5.mem a := hr.ml.frame hD (.refl _) fun q c => hfr5 q fun d => (LiT.sep c).1 d.ls
  have mls5 : MemLs C s5.mem a := hr.mls.frame hD (.refl _) fun q c => hfr5 q fun d => LsT.sep c d.ls
  have out : ∀ q, ¬ AtA q → s5.mem q = s.mem q := fun q hq => hfr5 q fun c => hq (.inl (.inr (.inl c.ls)))
  have lt : ∀ a', a'.lit = a.lit → a'.litR = a.litR → Lit.LitRep C S.keep s5.mem a' := fun a' h1 h2 =>
    hS.2.2.frame hD.reg h1 h2 fun q c => hfr5 q fun d => LvA.nlt (.inr (.inl d.ls)) c
  rcases hor with ⟨j, hj, hj1, hj2, rfl, L5⟩ | ⟨hno, rfl, r', P', hP', hr', h26'', L5⟩
  · have hjV : a.lvls j = xs.map a.lvl := by
      rcases R1.den j hj with ⟨-, -, g⟩ | ⟨g, -⟩
      · rw [g, hj2]
      · rw [hj1] at g; exact absurd g (by decide)
    exact ⟨hf5, j, a, putLvls_stored R1.inj hj hjV, rfl, by omega, .refl _, hj, ⟨⟨lv5,
      ⟨r1, P1, hP1, h26, L5, R2.move (.refl _) rfl (fun _ _ => rfl) hfr5⟩, ml5, mls5,
      hr.mi.frame hD hr.ls.nin rfl (Nat.le_refl _) fun q c => hfr5 q c.nll⟩, fun p ps q => (hS.2.1 p ps q).move h26 R1 L5 (.refl _) fun _ _ => rfl, lt _ rfl rfl⟩, out⟩
  · have hx := pushLs_ext a (xs.map a.lvl)
    exact ⟨hf5, a.nls, pushLs a (xs.map a.lvl), putLvls_new (R1.fresh hr.lv lt1 hno), rfl, by omega, hx, Nat.lt_succ_self _, ⟨⟨lv5.push _, ⟨r', P', hP', h26'', L5, R2.move hx rfl hr' hfr5⟩,
      ml5.frame hD hx fun _ _ => rfl, mls5.frame hD hx fun _ _ => rfl,
      hr.mi.frame hD hr.ls.nin rfl hx.nls fun q c => hfr5 q c.nll⟩, fun p ps q => (hS.2.1 p ps q).move h26 R1 L5 hx hr', lt _ rfl rfl⟩, out⟩

theorem llAt_lvl (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) : LlAt (lvlSvc hctx hD hX slot S) := by
  intro s a p xs hr hf hp hxs hlen p1 p2
  have hs1 : SSBn = 143881404416 := rfl
  exact ll_at_wp hD hX hr hf hp hxs hlen (by omega) p2
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lparOps_ok
#print axioms ConPanqueque.Lift.Stores.parAt_lvl
#print axioms ConPanqueque.Lift.Stores.llAt_lvl
