import ConPanqueque.Lift.Trial.RegState

/-!
# Trial: the counters at the start of a record

`Few`: the words that `nm_boundary` and the stores behind it write when the region is kept. **`rec_keep`**: the engine's invariant at `recStart fs` once they are written.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK relName ld32_congr pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Nf (LeqRep)
open scoped ConPanqueque.Lift.Nf
open NM.L2 (State NEnt recStart setT)

variable {σ : Type}

/-- `G_SS`, `G_FUEL`, `G_LSPN`, `G_NDECL`, `G_FLUSHES`, `G_SIPN`. -/
def Few (q : W) : Prop := q.toNat = 68719477760 ∨ q.toNat = 68719477800 ∨ q.toNat = 68719477848 ∨ q.toNat = 68719477856 ∨ q.toNat = 68719477864 ∨ q.toNat = 68719477928

section
variable {C : Ctx} {ops : NM.L2.AtomOps} {io : NM.L2.InstOps} {cmp : NM.L2.LvlCmp} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {slot : Nat → Nat → Nat} {hD : DomL C}
  {g : Gh} {m m' : W → W} {φ φ' : HolFfiState σ} {I : IdMap} {fs : State} {ch : W} {e : List Ent}

/-- **The tables do not read the counters.** -/
theorem tb_few' (h : (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e).J g m φ I fs) (hφ : SameF φ φ') (hm : ∀ q, ¬ Few q → m' q = m q) {f : State} (hf : f = fs ∨ f = recStart fs)
    (hle : fs.Le f) : (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e).J g m' φ' I f := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hpf⟩, hpr⟩, hfy⟩, hch⟩, hsub⟩, leq⟩, ct⟩, cfg⟩, more⟩, hcls⟩ := h
  rcases hf with rfl | rfl
  all_goals
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact TyRep.keep hD hty (IdExt.refl _ _) hle rfl rfl rfl (fun _ => rfl) fun q hq => hm q fun c => by unfold Few at c; have := TyOwn.num hq; omega
    · exact hpf.keep hle rfl fun _ => rfl
    · exact hpr.keep hD (IdExt.refl _ _) hle (fun neg => by cases neg <;> rfl) fun q hq => hm q fun c => by unfold Few at c; have := PrOwn.num hq; omega
    · exact hfy.keep hD (IdExt.refl _ _) hle rfl rfl (fun _ => rfl) rfl fun q hq => hm q fun c => by unfold Few at c; have := FyOwn.num hq; omega
    · exact hch.keep hD (IdExt.refl _ _) hle rfl fun q hq => hm q fun c => by unfold Few at c; have := ChOwn.num hq; omega
    · exact hsub.frame hD fun q hq => hm q fun c => by unfold Few at c; have := SubOwn.num hq; omega
    · exact leq.frame hD (.refl _) fun q hq => hm q fun c => by unfold Few at c; have := LeqOwn.nu hq; omega
    · exact ct.keep rfl (.refl _) fun q hq => hm q fun c => by unfold Few at c; have := AreaCt.nu hq; omega
    · exact cfg.keep hφ (.refl _) fun q hq => hm q fun c => by unfold Few at c; have := AreaGnu hq; omega
    · exact more
    · exact hcls.keep ⟨hle, rfl⟩ (fun _ => rfl) fun q hq => hm q fun c => by unfold Few at c; have := AreaCt.nu hq; omega

theorem tb_few (h : (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e).J g m φ I fs) (hφ : SameF φ φ') (hle : fs.Le (recStart fs)) (hm : ∀ q, ¬ Few q → m' q = m q) :
    (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e).J g m' φ' I (recStart fs) := tb_few' h hφ hm (.inr rfl) hle
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T T' : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : NM.L2.LvlCmp} {ch : W} {e : List Ent}

/-- The stack of the scratch words starts elsewhere. -/
theorem EPre.ssTo (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {b' : W} (hb : TopOK b') (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, q ≠ GSS → s'.mem q = s.mem q) (e : s'.mem GSS = b') (hJ : T'.J ty s'.mem s'.ffi I fs) : EPre (lvlSvc hctx hD hX slot S) T' nn ty b' s' I fs := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, -⟩ := h
  have hv := hp.evm
  obtain ⟨Sv, F, hM⟩ := hv.mach
  have eS := GSS_nat; have eE := GEP_nat
  have o : ∀ q, (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ q = GEP) → s'.mem q = s.mem q := fun q hq => hm q fun c => by
    subst c
    rcases hq with c | c | c | c | c | c | c
    · have := c.cases; omega
    · unfold AreaC at c; omega
    · unfold AreaN at c; omega
    · unfold AreaFC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · have := congrArg BitVec.toNat c; omega
  have hfu : s'.mem GFUEL = s.mem GFUEL := hm _ (by decide)
  have hAt : ∀ a, AtA a → s'.mem a = s.mem a := fun a ha => hm a fun c => (lvlSvc hctx hD hX slot S).sep a ha (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))))
  have hev : EvM (lvlSvc hctx hD hX slot S) cells nn ty b' s'.mem s'.ffi I fs :=
    ⟨⟨Sv, F, hM.own_same fun a ha => o a (ha.elim .inl fun q => by simp [q])⟩,
      hv.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha]),
      hv.frc.frame (IdExt.refl _ _) (Grow.refl _) fun a ha => o a (by simp [ha]),
      hv.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha]),
      hv.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha]),
      hv.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha]),
      (lvlSvc hctx hD hX slot S).frame _ _ _ hAt hv.lvl, e, hv.hint.same hφ⟩
  refine ⟨⟨cells, ⟨hev, hp.evc, hb, hp.wf, hp.cok⟩, ?_⟩, ?_, hJ⟩
  · refine hT.frame hV.reg hv.far (fun _ _ => rfl) fun q hq => hm q fun c => ?_
    subst c
    have e0 : GFC.toNat = 68719477792 := rfl
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    rcases hq with hq | hq
    · have := congrArg BitVec.toNat hq; omega
    · unfold T64.Own at hq; omega
  · exact hCo.keep (IdExt.refl _ _) (.refl _) (Nat.le_refl _) rfl hfu

/-- **The start of a record in a region that is kept.** -/
theorem rec_keep (hV : EnvN (lvlSvc hctx hD hX slot S)) {l : List (Nat × Nat)} {c c0 : Lsp}
    (h : EPre (lvlSvc hctx hD hX slot S) (((tb C hD S Lp Rl nn slot cmp ch e).withSip l).withLsp c) nn ty b s I fs) {b' : W} (hb : TopOK b') (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ Few q → s'.mem q = s.mem q) (e1 : s'.mem GSS = b') (e2 : s'.mem GFUEL = burnW none) (e3 : s'.mem SIPN = 0) (e4 : s'.mem LSPN = 0) (h0 : c0.n = 0) :
    EPre (lvlSvc hctx hD hX slot S) (((tb C hD S Lp Rl nn slot cmp ch e).withSip []).withLsp c0) nn ty b' s' I (recStart fs) := by
  have hle : fs.Le (recStart fs) := (NM.L2.setT_spec h.wf h.cok fun t => { t with burn := none, sip := [] }).1
  have hJ : (((tb C hD S Lp Rl nn slot cmp ch e).withSip []).withLsp c0).J ty s'.mem s'.ffi I (recStart fs) :=
    ⟨⟨tb_few h.tab.1.1 hφ hle hm, ⟨rfl, fun _ hp => (nomatch hp), e3, by decide, fun i p q => by simp at q⟩⟩, ⟨by rw [h0]; exact e4, by omega, fun q h1 h2 => by omega⟩⟩
  have n1 := GSS_nat
  have n2 : GFUEL.toNat = 68719477800 := rfl
  -- the counters
  let m1 : W → W := fun q => if q = GSS ∨ q = GFUEL then s.mem q else s'.mem q
  have m1s : ∀ q, ¬ (Few q ∧ q ≠ GSS ∧ q ≠ GFUEL) → m1 q = s.mem q := fun q hq => by
    show (if q = GSS ∨ q = GFUEL then s.mem q else s'.mem q) = _
    by_cases c : q = GSS ∨ q = GFUEL
    · rw [ite_eq_left c]
    · rw [ite_eq_right c]
      exact hm q fun f => hq ⟨f, fun x => c (.inl x), fun x => c (.inr x)⟩
  have st1 := h.own (T' := svcTrue _) (s' := ⟨m1, s'.clock, s'.ffi⟩) hV hφ (O := fun q => Few q ∧ q ≠ GSS ∧ q ≠ GFUEL) (fun q ⟨f, f1, f2⟩ => by
    have g1 : q.toNat ≠ 68719477760 := fun x => f1 (BitVec.eq_of_toNat_eq (by rw [x, n1]))
    have eE := GEP_nat
    have e0 : GFC.toNat = 68719477792 := rfl
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    unfold Few at f
    refine ⟨?_, fun c => ?_, ?_, f2⟩
    · rintro (c | c | c | c | c | c | c | rfl | rfl)
      · have := c.cases; omega
      · unfold AreaC at c; omega
      · unfold AreaN at c; omega
      · unfold AreaFC at c; omega
      · unfold AreaL at c; omega
      · unfold AreaK at c; omega
      · unfold AreaT SSBn at c; omega
      · exact f1 rfl
      · omega
    · have := c.imp LvA.num Lit.LtA.num; omega
    · rintro (c | rfl | c)
      · unfold AreaFC at c; omega
      · omega
      · unfold T64.Own at c; omega) m1s trivial
  -- the probe budget
  let m2 : W → W := fun q => if q = GSS then s.mem q else s'.mem q
  have m2s : ∀ q, q ≠ GFUEL → m2 q = m1 q := fun q hq => by
    show (if q = GSS then s.mem q else s'.mem q) = if q = GSS ∨ q = GFUEL then s.mem q else s'.mem q
    by_cases c : q = GSS
    · rw [ite_eq_left c, ite_eq_left (.inl c)]
    · rw [ite_eq_right c, ite_eq_right (not_or.mpr ⟨c, hq⟩)]
  have hG : m2 GFUEL = burnW none := by show (if GFUEL = GSS then _ else s'.mem GFUEL) = _; rw [ite_eq_right (by decide)]; exact e2
  have hS : ∀ a, AreaS a ∨ AreaFC a → a ≠ GFUEL := fun a ha c => by
    subst c
    rcases ha with ha | ha
    · have := ha.cases; omega
    · unfold AreaFC at ha; omega
  have hd : C.dom GFUEL = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  have hc := st1.pre.cols
  have st2 := (st1.pre.tyw (s' := ⟨m2, s'.clock, s'.ffi⟩) (ty' := ty) (T' := svcTrue _) hV (fun t => { t with burn := none, sip := [] }) (.refl _)
    (fun _ _ _ q => q.quiet (fun a ha => m2s a (hS a (.inl ha))) fun a ha => m2s a (hS a (.inr ha))) (fun a ha _ => m2s a fun c => ha (.inr (.inr c))) ⟨rfl, rfl⟩ rfl rfl rfl
    { hc with burn := by rw [ld64, ite_eq_left hd]; exact congrArg some hG, burnLt := fun k q => nomatch q } trivial).2
  -- the scratch stack
  exact st2.pre.ssTo hV hb (.refl _) (fun q hq => by show s'.mem q = if q = GSS then s.mem q else s'.mem q; rw [ite_eq_right hq]) e1 hJ
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.rec_keep
