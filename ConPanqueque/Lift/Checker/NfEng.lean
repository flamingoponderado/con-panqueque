import ConPanqueque.Lift.Checker.NfEq
import ConPanqueque.Lift.Checker.MajorPrf

/-!
# the comparison of levels inside the engine

`RestSvc.withLeq`: the engine's tables together with the stored normal forms and the memo of the comparisons.  `LeqIn`: a service that holds
them.  **`lvsEqAt_of`**: the contract `LvsEqAt` is met, so `whnf_tower` no longer assumes it (**`whnf_tower2`**).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms LitOps LvlOps)

variable {σ : Type}

/-- Where the level store lies, without the gap for the table of the normal forms. -/
theorem lvA_num {q : W} (h : LvA q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
    (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 165356240896) ∨ (167503724544 ≤ q.toNat ∧ q.toNat < 171798691840) := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e5 : nLINST.d.toNat = 68719481024 := rfl
  have e6 : nLINST.p.toNat = 167503724544 := rfl
  have e7 : nLSINST.d.toNat = 68719481088 := rfl
  have e8 : nLSINST.p.toNat = 169651208192 := rfl
  have e9 : nINST.d.toNat = 68719480960 := rfl
  have e10 : nINST.p.toNat = 163208757248 := rfl
  unfold LvA LiOwn LvOwn LsOwn T64.Own T8.Own at h; omega

/-- The words of the comparison are no words of the engine, of the level store or of the table of constants. -/
theorem leqOwn_sep {q : W} (h : LeqOwn q) : ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) ∧ ¬ AtA q ∧
    ¬ FcOwn q ∧ ¬ FuelA q ∧ ¬ AreaCt q := by
  have n := h.num
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e5 := GSS_nat; have e6 := GEP_nat
  refine ⟨?_, fun c => ?_, ?_, fun c => by omega, fun c => by unfold AreaCt at c; omega⟩
  · rintro (c | c | c | c | c | c | c | rfl | rfl)
    · have := c.cases; omega
    · unfold AreaC at c; omega
    · unfold AreaN at c; omega
    · unfold AreaFC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT SSBn at c; omega
    · omega
    · omega
  · have := c.imp lvA_num Lit.LtA.num; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; omega

theorem leqOwn_out {q : W} (h : LeqOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ ¬ FuelA q := by
  obtain ⟨h1, h2, h3, h4, -⟩ := leqOwn_sep h
  refine ⟨?_, h3, h4⟩
  rintro (c | c | c | c | c | c | c)
  all_goals first | exact h2 c | exact h1 (by simp [c])

/-! ### The service -/

/-- Tables that the comparison does not touch. -/
def LeqFree (T : RestSvc σ AtA) : Prop :=
  ∀ {ty m m' φ φ' I fs}, T.J ty m φ I fs → SameF φ φ' → (∀ q, ¬ LeqOwn q → m' q = m q) → T.J ty m' φ' I fs

/-- The service holds the comparison's store, and lets it change. -/
structure LeqIn (C : Ctx) (T : RestSvc σ AtA) : Prop where
  get : ∀ {ty m φ I fs}, T.J ty m φ I fs → LeqRep C m fs.atoms
  put : ∀ {ty m m' φ φ' I fs}, T.J ty m φ I fs → SameF φ φ' → LeqRep C m' fs.atoms → (∀ q, ¬ LeqOwn q → m' q = m q) → T.J ty m' φ' I fs

/-- Tables `T` and the store of the comparison. -/
def _root_.ConPanqueque.Lift.Stores.RestSvc.withLeq (T : RestSvc σ AtA) (C : Ctx) (hD : DomL C) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ LeqRep C m fs.atoms
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.frame hD h3.atoms fun q hq =>
    have ⟨a, b, c⟩ := leqOwn_out hq
    h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

theorem leqIn_withLeq {C : Ctx} {hD : DomL C} {T : RestSvc σ AtA} (h : LeqFree T) : LeqIn C (T.withLeq C hD) :=
  ⟨fun h => h.2, fun hj h1 h2 h3 => ⟨h hj.1 h1 h3, h2⟩⟩

theorem LeqIn.withCt {C : Ctx} {T : RestSvc σ AtA} (h : LeqIn C T) {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} :
    LeqIn C (T.withCt C S Lp Rl nn) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep rfl (.refl _) fun q hq => h3 q fun c => (leqOwn_sep c).2.2.2.2 hq⟩⟩

/-- **At the start** the store is empty: `lvl_init` leaves `LvlStart`. -/
theorem leqRep_start {C : Ctx} {m : W → W} (h : LvlStart C m) (a : Atoms) : LeqRep C m a := by
  have t1 : T64.Map64 C m nLVNF.d nLVNF.p 26 fun _ => 0 := h.tabs nLVNF (by decide)
  have t2 : T64.Map64 C m nLVEQ.d nLVEQ.p 24 fun _ => 0 := h.tabs nLVEQ (by decide)
  exact ⟨⟨by rw [h.lnfp]; decide, by rw [h.lnfp]; decide, by rw [h.lnfp]; decide, _, t1, fun _ hk => absurd rfl hk⟩, ⟨_, t2, fun _ hk => absurd rfl hk⟩⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- **The engine's invariant stays when the comparison writes its store.** -/
theorem EPre.leq (hV : EnvN (lvlSvc hctx hD hX slot S)) (hL : LeqIn C T) {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : NM.L2.State}
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hs : LeqSt C fs.atoms s.mem s.ffi s') :
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  have hm := hp.evm
  obtain ⟨Sv, F, hM⟩ := hm.mach
  have o : ∀ q, (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) → s'.mem q = s.mem q :=
    fun q hq => hs.out q fun c => (leqOwn_sep c).1 hq
  have hev : EvM (lvlSvc hctx hD hX slot S) cells nn ty b s'.mem s'.ffi I fs :=
    ⟨⟨Sv, F, hM.own_same fun a ha => o a (ha.elim .inl fun q => by simp [q])⟩,
      hm.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha]),
      hm.frc.frame (IdExt.refl _ _) (Grow.refl _) fun a ha => o a (by simp [ha]),
      hm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha]),
      hm.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha]),
      hm.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha]),
      (lvlSvc hctx hD hX slot S).frame _ _ _ (fun a ha => hs.out a fun c => (leqOwn_sep c).2.1 ha) hm.lvl, (o _ (by simp)).trans hm.ss, hm.hint.same hs.ffi⟩
  refine ⟨hs.ffi, IdExt.refl _ _, rfl, Grow.refl _, .refl _, ⟨rfl, rfl⟩, ⟨⟨cells, ⟨hev, hp.evc, hp.top, hp.wf, hp.cok⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hT.frame hV.reg hm.far (fun _ _ => rfl) fun q hq => hs.out q fun c => (leqOwn_sep c).2.2.1 (.inr hq)
  · exact hCo.keep (IdExt.refl _ _) (.refl _) (Nat.le_refl _) rfl
  · exact hL.put hJ hs.ffi hs.rep hs.out
  · exact Keep.of_out (by have := hp.top.hi; have hs2 : SSE = 148176367616 := rfl; omega) fun a ha => o a (by simp [ha])

/-- **The comparison of level lists** meets its contract. -/
theorem lvsEqAt_of (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hL : LeqIn C T) {cmp : LvlCmp} (hcmp : cmp.OK) :
    LvsEqAt (lvlSvc hctx hD hX slot S) T cmp nn := fun ty b s I fs x y h hx hy _ _ => by
  have hr := h.rep.1
  rw [Nf.Fd_lvs_eq hctx]
  refine (Nf.lvs_eq_wp hctx hD hX hX1 hr.lv hr.ls (hL.get h.tab) hx hy (by obtain ⟨_, hq, -⟩ := h.far; exact hq.evm.hint)).imp ?_ fun _ _ _ q => q
  rintro r s' ⟨h1, h2⟩
  exact ⟨_, fs, I, ty, ⟨rfl, rfl, by rw [hcmp.eqs _ _ _ hx hy]; exact h2⟩, h.leq hV hL h1⟩

variable {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}

/-- **The recursion at the proved machine**, with the comparison of levels proved. -/
theorem whnf_tower2 {M : Nat} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hL : LeqIn C T) (hSu : SuccRd (lvlSvc hctx hD hX slot S) T nn)
    (hLc : LitCtorAt (lvlSvc hctx hD hX slot S) T li nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T (towSb (lvlOps slot) (lvlInst slot) li lo cmp) nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      InferAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ ConvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      PrfAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ FastAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      CnvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ ChkAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      LitAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N → WfAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N → WgAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N → MwAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      WfAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N :=
  whnf_tower hcmp hX1 hV hT hSu (lvsEqAt_of hX1 hV hL hcmp) hLc hLit hI hLi hMw
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lvsEqAt_of
#print axioms ConPanqueque.Lift.Stores.whnf_tower2
#print axioms ConPanqueque.Lift.Stores.leqRep_start
