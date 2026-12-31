import ConPanqueque.Lift.Checker.ByteSt
import ConPanqueque.Lift.Checker.FastEnd

/-!
# the two caches of classes

**`Mach.putFlag`**: the flags of a value are written.  **`RestSvc.withCls`**: the tables of the engine with the classes kept in the flags of the values
and in the rows of the constants; **`clsIn_of`**: they are what the readers use.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD)

open ConPanqueque.Lift.Lvl
open NM.L2 (LvlCmp InstOps State VOK fast2 constTC2)

variable {σ : Type}

/-- The flags of a value. -/
def Gh.putF (g : Gh) (v : Nat) (w : W) : Gh := { g with col := fun c' v' => if 6 ≤ c' ∧ v' = v then w else g.col c' v' }

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- **The flags of a value are written.** -/
theorem Mach.putFlag {m : W → W} (h : Mach C m I S F cells nn fs ty) {v : Nat} (h0 : 0 < v) (hv : v < fs.vals.size) {w : W} (hw : w.toNat < 256) :
    ∃ m', st8 C m (rowV (I.V v) + 21) w = some m' ∧ Mach C m' I S F cells nn fs (ty.putF v w) ∧ ∀ a, a ≠ align8 (rowV (I.V v) + 21) → m' a = m a := by
  obtain ⟨-, v1, v2, v3⟩ := h.st.aux h0 hv
  obtain ⟨-, -, -, hn, -, -, -, -, -, e21, -⟩ := rowW_addr (i := I.V v) (by omega)
  have ha8 := align8_toNat (rowV (I.V v) + 21)
  have hDV := h.st.val.dom
  have hd : C.dom (align8 (rowV (I.V v) + 21)) = true := hDV.lo _ (by omega) (by omega) (by omega)
  obtain ⟨m', e, r1, r3, r4, r5, r6⟩ := st8_frame (C := C) (m := m) (a := rowV (I.V v) + 21) w hd
  refine ⟨m', e, ?_, r3⟩
  have low : ∀ a : W, a.toNat ≠ (align8 (rowV (I.V v) + 21)).toNat → m' a = m a := fun a q => r3 a (ne_of_toNat q)
  have half : ∀ a : W, a.toNat % 4 = 0 → a.toNat ≠ 32 * (I.V v).toNat + 20 → ld32 C m' a = ld32 C m a := fun a a1 a2 => r5 a a1 (by omega)
  have hl1 := h.st.val.lb.hi; have hl2 := h.st.val.lnb.hi
  have eVT : VT.toNat = 68719481216 := rfl
  have eVN : VN.toNat = 68719477768 := rfl
  have eSP : SPP.toNat = 68719477776 := rfl
  have hix : ∀ a, IxOwn S a → m' a = m a := fun a q => low a fun q2 => by
    have hs1 := h.st.val.lb.ty; have hs2 := h.st.val.lnb.ty
    have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.st.val.two.le
    unfold IxOwn at q; unfold ConPanqueque.Lift.Memo.Apart at hs1 hs2; omega
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.st.val.two.le
  have hbf := h.st.val.idx.fits; have hba := h.st.val.idx.al
  have sp1 := h.st.val.sp1
  have hval : ValRep C m' S := { h.st.val with
    two := h.st.val.two.frame (fun a a1 a2 _ => hix a (.inl ⟨a1, a2⟩))
      (fun a a1 a2 => hix a (.inr (.inl ⟨by omega, a2⟩))) (fun a a1 a2 => hix a (.inr (.inr ⟨a1, a2⟩)))
    idx := h.st.val.idx.frame (hix _ (.inl (by decide))) (hix _ (.inl (by decide))) (hix _ (.inl (by decide)))
      fun j hj => hix _ (.inr (.inl (by
        have q1 := align8_toNat (slot4 S.b j)
        have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
        omega)))
    nxt := (low VN (by omega)).trans h.st.val.nxt
    spw := (low SPP (by omega)).trans h.st.val.spw
    cnt := (hix _ (.inl (by decide))).trans h.st.val.cnt
    rows := fun i i1 i2 => by
      have hr := h.st.val.rows i i1 i2
      have r0 := rowV_toNat (i := i) (by omega)
      have r8 : (rowV i + 8).toNat = 32 * i.toNat + 8 := by rw [← r0]; exact addK _ 8 (by omega)
      have r20 : (rowV i + 20).toNat = 32 * i.toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
      have w0 : m' (rowV i) = m (rowV i) := low _ (by omega)
      have w8 := half (rowV i + 8) (by omega) (by omega)
      have b20 : ld8 C m' (rowV i + 20) = ld8 C m (rowV i + 20) := r4 _ (ne_of_toNat (by omega))
      generalize S.key i = k at hr ⊢
      cases k with
      | row t a b k =>
        obtain ⟨hp, h1, h2, h3⟩ := hr
        exact ⟨hp, by simp only [ld64, w0]; exact h1, b20.trans h2, fun e => w8.trans (h3 e)⟩
      | app hd as =>
        obtain ⟨p, p0, p1, h1, h2, h3, h4, hl, ⟨w, h5, hw⟩, h6, h7⟩ := hr
        have q4 : (rowV i + 4).toNat = 32 * i.toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
        have w20 : ∀ w, ld32 C m (rowV i + 20) = some w → w >>> (16 : Nat) = BitVec.ofNat 64 as.length → ∃ w, ld32 C m' (rowV i + 20) = some w ∧ w >>> (16 : Nat) = BitVec.ofNat 64 as.length := fun w h5 hw => by
          by_cases q : i.toNat = (I.V v).toNat
          · obtain ⟨x', x1, x2⟩ := r6 (rowV i + 20) w (by omega) (by omega) h5
            exact ⟨x', x1, x2.trans hw⟩
          · exact ⟨w, (half _ (by omega) (by omega)).trans h5, hw⟩
        refine ⟨p, p0, p1, (half _ (by omega) (by omega)).trans h1, h2, b20.trans h3, w8.trans h4, hl, w20 w h5 hw, fun j x hx => ?_, fun x hx => (half _ (by omega) (by omega)).trans (h7 x hx)⟩
        have hj : j < as.length := (List.getElem?_eq_some_iff.mp hx).1
        have e4 : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        have e5 := slot4_toNat (b := p <<< (2 : Nat)) (n := as.length) (by omega) (Nat.le_of_lt hj)
        exact (half _ (by omega) (by omega)).trans (h6 j x hx) }
  have hF : ∀ a, AreaF F a → m' a = m a := fun a q => r3 a fun e => h.st.sep a (by
    rw [e]
    by_cases q : (align8 (rowV (I.V v) + 21)).toNat < 2 ^ 33
    · exact .inl ⟨by omega, q⟩
    · exact .inr (.inr (.inr (.inl (by omega))))) q
  refine { h with
    st := { h.st with val := hval, fra := h.st.fra.frame hF }
    memo := h.memo.frame (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun a ha => r3 a fun e => ?_)
      fun f hf o ho => ld32_congr (h.cells.al f hf o ho) (hF _ (h.st.cell_in hf ho).2)
    org := h.org.frame (.refl _ _) rfl (Nat.le_refl _) rfl fun u u0 u1 => ?_
    col := ⟨fun u u0 u1 d => ?_, fun d u hu => ?_, fun n f q0 => ?_⟩
    pool := by
      have q := h.pool.frame h.st.val.sp1 fun a a1 a2 => low a (by omega)
      exact ⟨q.le, q.rd⟩
    dep := h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => by
      rcases ha with ha | ⟨f, hf, rfl⟩ | ha
      · exact low a (by omega)
      · exact hF _ (.inl (by
          obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
          obtain ⟨r0, -, -⟩ := h.st.fw_al hf
          omega))
      · unfold AreaFC at ha; exact low a (by omega) }
  · unfold AreaM at ha; rw [e] at ha; omega
  · obtain ⟨a1, a2, a3, a4⟩ := h.st.aux u0 u1
    exact low _ (by omega)
  · obtain ⟨a1, a2, a3, a4⟩ := h.st.aux u0 u1
    have old := h.col.rd u u0 u1 d
    show _ = some (if 6 ≤ d ∧ u = v then w else ty.col d u)
    by_cases hd5 : d ≤ 5
    · rw [rowW_colA hd5] at old ⊢
      rw [ite_eq_right (by omega), ← old]
      have hn' := colA_nat (i := I.V u) (by omega) d
      exact half _ (by omega) (by omega)
    · have this : ∀ m : W → W, rowW C m (I.V u) d = ld8 C m (rowV (I.V u) + 21) := fun m => by
        rcases d with _ | _ | _ | _ | _ | _ | d <;> first | rfl | exact absurd (by decide) hd5
      obtain ⟨-, -, -, e4, -⟩ := rowW_addr (i := I.V u) (by omega)
      by_cases e : u = v
      · subst e
        rw [ite_eq_left ⟨by omega, rfl⟩, this, r1, Nat.mod_eq_of_lt hw]
        exact congrArg some (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega))
      · rw [ite_eq_right (fun q => e q.2), ← old, this, this]
        refine r4 _ fun q => e (h.st.vf.ids.V_inj u0 u1 h0 hv (BitVec.eq_of_toNat_eq ?_))
        have q := congrArg BitVec.toNat q
        omega
  · show (if 6 ≤ d ∧ u = v then w else ty.col d u) = 0
    rw [ite_eq_right (by omega)]; exact h.col.zero d u hu
  · obtain ⟨a2, a3, a4, -⟩ := h.st.taux q0
    have q : ∀ d, d ≤ 5 → rowW C m' (I.T n f) d = rowW C m (I.T n f) d := fun d hd5 => by
      rw [rowW_colA hd5, rowW_colA hd5]
      have hn' := colA_nat (i := I.T n f) (by omega) d
      exact half _ (by omega) (by omega)
    rw [q 1 (by decide), q 2 (by decide)]; exact h.col.lrd n f q0

end

/-! ### The step of the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- **The engine writes a cache of its own**: words of the value rows that the stores do not read, or of the constant table. -/
theorem EPre.cache (hV : EnvN (lvlSvc hctx hD hX slot S)) {ty ty' : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {m' : W → W}
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    (hM : ∀ S F cells, Mach C s.mem I S F cells nn fs ty → Mach C m' I S F cells nn fs ty') (hm : ∀ a, ¬ MemoA a → ¬ AreaCt a → m' a = s.mem a)
    (gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool) (hc : Cols C ty' m' I fs) (hJ : T.J ty' m' s.ffi I fs) :
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I fs := by
  obtain ⟨⟨cells, hp, hT⟩, -, -⟩ := h
  obtain ⟨Sv, F, hMa⟩ := hp.evm.mach
  have e1 := GSS_nat; have e2 := GEP_nat
  have hS : ∀ a, MemoA a → FuelA a ∨ AreaS a := fun a q => by
    rcases q with q | q | q
    · exact .inr (.inl (.inl (by omega)))
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inl q
  have o : ∀ a, (AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ AreaT a ∨ a = GSS ∨ a = GEP) → m' a = s.mem a := fun a ha => by
    refine hm a (fun q => ?_) fun q => ?_
    · have q : (2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat < 312995741696 + 2 ^ 30) ∨ (68719479328 ≤ a.toNat ∧ a.toNat < 68719479360) := q
      unfold AreaC AreaN AreaFC AreaL AreaK AreaT SSBn at ha
      rcases ha with p | p | p | p | p | p | p | p <;> first | omega | (rw [p] at q; omega)
    · unfold AreaCt at q
      unfold AreaC AreaN AreaFC AreaL AreaK AreaT SSBn at ha
      rcases ha with p | p | p | p | p | p | p | p <;> first | omega | (rw [p] at q; omega)
  have hL : ∀ a, AtA a → m' a = s.mem a := fun a ha => hm a
    (fun q => (hS a q).elim (fun e => hV.fuel a e ha) fun e => (lvlSvc hctx hD hX slot S).sep a ha (.inl e))
    fun q => q.sep.1 (.inr (.inr (.inr (.inr (.inr (.inr ha))))))
  refine ⟨SameF.refl _, IdExt.refl _ _, rfl, Grow.refl _, .refl _, gh, ⟨⟨cells, ⟨⟨⟨Sv, F, hM Sv F cells hMa⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.evm.hint⟩,
    hp.evc, hp.top, hp.wf, hp.cok⟩, ?_⟩, hc, hJ⟩, fun a a1 a2 a3 => ?_⟩
  · exact hp.evm.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha])
  · exact hp.evm.frc.frame (IdExt.refl _ _) (Grow.refl _) fun a ha => o a (by simp [ha])
  · exact hp.evm.nod.frame (fun n hn => hMa.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha])
  · exact hp.evm.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha])
  · exact (lvlSvc hctx hD hX slot S).frame _ _ _ hL hp.evm.lvl
  · exact (o _ (by simp)).trans hp.evm.ss
  · refine hT.frame hV.reg hp.evm.far (fun _ _ => rfl) fun q hq => hm q (fun c => ?_) fun c => c.sep.2.1 (.inr hq)
    have e0 : GFC.toNat = 68719477792 := rfl
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    have c : (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ q.toNat ∧ q.toNat < 312995741696 + 2 ^ 30) ∨ (68719479328 ≤ q.toNat ∧ q.toNat < 68719479360) := c
    rcases hq with hq | hq
    · rw [hq] at c; omega
    · unfold T64.Own at hq; omega
  · have := hp.top.hi
    have q := align8_toNat a
    refine ld32_congr a2 (o _ (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold AreaT SSBn SSE at *; omega
end

/-! ### The service -/

/-- **The classes kept in memory** are those of the model, from now on. -/
structure ClsRep (C : Ctx) (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (g : Gh) (m : W → W) (fs : State) : Prop where
  vz : ∀ v, fs.vals.size ≤ v → g.col 6 v = 0
  v : ∀ v, 0 < v → v < fs.vals.size → g.col 6 v &&& 3 = 0 ∨ ∃ r, g.col 6 v &&& 3 = tri r ∧ VCls ops io cmp fs v r
  c : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → ∃ w y, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ w ≠ 0 ∧ w.toNat < 2 ^ 25 ∧
    ld8 C m (94489280512 + w <<< (7 : Nat) + 2) = some y ∧ (y = 0 ∨ ∃ r, y - 1 = tri r ∧ CCls ops io cmp fs c r)
  /-- the constants have rows of their own -/
  ci : ∀ c c' w, c < 2 ^ 27 → c' < 2 ^ 27 → (fs.ct c).kind ≠ 0 → (fs.ct c').kind ≠ 0 → ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w →
    ld32 C m (98784247808 + nw c' <<< (2 : Nat)) = some w → c = c'
  ar : ArOK fs

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {g g' : Gh} {m m' : W → W} {fs fs' : State}

theorem VCls.up {v : Nat} {r : Option Bool} (h : VCls ops io cmp fs v r) (hu : UpS fs fs') : VCls ops io cmp fs' v r := fun t ht => h t (hu.trans ht)
theorem CCls.up {c : Nat} {r : Option Bool} (h : CCls ops io cmp fs c r) (hu : UpS fs fs') : CCls ops io cmp fs' c r := fun t ht => h t (hu.trans ht)

theorem ClsRep.keep (h : ClsRep C ops io cmp g m fs) (hu : UpS fs fs') (hg : ∀ v, g'.col 6 v = g.col 6 v) (e : ∀ q, AreaCt q → m' q = m q) : ClsRep C ops io cmp g' m' fs' := by
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C m' (98784247808 + nw c <<< (2 : Nat)) = ld32 C m (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (e _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  refine ⟨fun v hv => ?_, fun v h0 hv => ?_, fun c hc hk => ?_, fun c c' w hc hc' hk hk' => ?_, h.ar.up hu⟩
  · rw [hg]; exact h.vz v (Nat.le_trans (Nat.le_of_not_lt fun q => Nat.lt_irrefl _ (hu.le.vlt q)) hv)
  · rw [hg]
    by_cases q : v < fs.vals.size
    · exact (h.v v h0 q).imp_right fun ⟨r, r1, r2⟩ => ⟨r, r1, r2.up hu⟩
    · rw [h.vz v (Nat.le_of_not_lt q)]; exact .inl rfl
  · rw [hu.le.ct] at hk
    obtain ⟨w, y, a1, a2, a3, a4, a5⟩ := h.c c hc hk
    refine ⟨w, y, (e32 c hc).trans a1, a2, a3, ?_, a5.imp_right fun ⟨r, r1, r2⟩ => ⟨r, r1, r2.up hu⟩⟩
    rw [← a4]
    exact ld8_congr (e _ (by have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); rw [ctA a3 (by decide)] at this; have e : (2 : W).toNat = 2 := rfl; unfold AreaCt; omega))
  · rw [hu.le.ct] at hk hk'
    rw [e32 c hc, e32 c' hc']; exact h.ci c c' w hc hc' hk hk'
end

/-- **The tables `T` and the classes.** -/
def RestSvc.withCls (T : RestSvc σ AtA) (C : Ctx) (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ ClsRep C ops io cmp g m fs
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep ⟨h3, h4⟩ (fun v => h6.col 6 v (by decide) (by decide) (by decide) (by decide))
    fun q hq => h7 q hq.sep.1 hq.sep.2.1 hq.sep.2.2⟩
  pool h := ⟨T.pool h.1, h.2.keep (.refl _) (fun _ => rfl) fun _ _ => rfl⟩

/-- Tables that a write of a class does not touch. -/
structure ClsFree (C : Ctx) (T : RestSvc σ AtA) : Prop where
  v : ∀ {g m m' φ I fs v} {w : W}, T.J g m φ I fs → v < fs.vals.size → w.toNat < 4 → (∀ q, ¬ MemoA q → m' q = m q) → T.J (g.putF v (g.col 6 v ||| w)) m' φ I fs
  c : ∀ {g m m' φ I fs} {w x : W}, T.J g m φ I fs → w.toNat < 2 ^ 25 → st8 C m (94489280512 + w <<< (7 : Nat) + 2) x = some m' → T.J g m' φ I fs

theorem MemoA.out {q : W} (h : MemoA q) : ¬ AreaCt q ∧ ¬ Nf.LeqOwn q := by
  have hS : FuelA q ∨ AreaS q := by
    rcases h with q | q | q
    · exact .inr (.inl (.inl (by omega)))
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inl q
  refine ⟨fun c => ?_, fun c => ?_⟩
  · exact hS.elim (fun e => c.sep.2.2 e) fun e => c.sep.1 (.inl e)
  · have := leqOwn_out c
    exact hS.elim (fun e => this.2.2 e) fun e => this.1 (.inl e)

theorem st8_out {C : Ctx} {m m' : W → W} {a x : W} (h : st8 C m a x = some m') (y : W) (hy : ld8 C m a = some y) : ld8 C m' a = some (BitVec.ofNat 64 (x.toNat % 256)) ∧
    (∀ c, c ≠ align8 a → m' c = m c) ∧ (∀ b, b ≠ a → ld8 C m' b = ld8 C m b) ∧
    (∀ b : W, b.toNat % 4 = 0 → ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 4) → ld32 C m' b = ld32 C m b) := by
  have hd : C.dom (align8 a) = true := by
    rw [ld8_eq] at hy
    by_cases q : C.dom (align8 a) = true
    · exact q
    · rw [ite_eq_right q] at hy; exact nomatch hy
  obtain ⟨m2, e, h1, h2, h3, h4, -⟩ := st8_frame (C := C) (m := m) x hd
  obtain rfl := Option.some.inj (h.symm.trans e)
  exact ⟨h1, h2, h3, h4⟩

theorem ClsFree.withCt {C : Ctx} {T : RestSvc σ AtA} (h : ClsFree C T) {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) :
    ClsFree C (T.withCt C S Lp Rl nn) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, hj.2.keep rfl (.refl _) fun q hq => hm q fun c => c.out.1 hq⟩
  c {g m m' φ I fs w x} hj hw hs := by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    obtain ⟨m2, e, -, h2, h3, h4, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ (by unfold AreaCt; omega) (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    refine ⟨h.c hj.1 hw hs, hj.2.keep' rfl (.refl _) (fun c hc => ?_) (fun w' k hw' k1 k2 k3 => ?_) (fun w' k hw' k1 => ?_) (fun b b1 b2 b3 => h4 b b1 (by omega)) fun w' hw' => ld64_congr' (h2 _ (ne_of_toNat (by
      have q := ctA hw' (k := 56) (by decide)
      rw [show (56 : W).toNat = 56 from rfl] at q; omega)))⟩
    · have := cxA hc; exact h4 _ (by omega) (by omega)
    · have q := ctA hw' k1
      have : k.toNat ≠ 0 := fun e => k3 (BitVec.eq_of_toNat_eq e)
      exact h4 _ (by omega) (by omega)
    · have q := ctA hw' (k := k) (by omega)
      exact h3 _ (ne_of_toNat (by omega))

theorem ClsFree.withLeq {C : Ctx} {T : RestSvc σ AtA} (h : ClsFree C T) (hD : DomL C) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (RestSvc.withLeq T C hD) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, hj.2.frame hD (.refl _) fun q hq => hm q fun c => c.out.2 hq⟩
  c {g m m' φ I fs w x} hj hw hs := by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
    obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ ha (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    exact ⟨h.c hj.1 hw hs, hj.2.frame hD (.refl _) fun q hq => h2 q fun e => (leqOwn_sep hq).2.2.2.2 (e ▸ ha)⟩

theorem LeqIn.withCls {C : Ctx} {T : RestSvc σ AtA} (h : LeqIn C T) {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} : LeqIn C (T.withCls C ops io cmp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, hj.2.keep (.refl _) (fun _ => rfl) fun q hq => h3 q fun c => (leqOwn_sep c).2.2.2.2 hq⟩⟩

theorem or_and3 (fl t : W) : (fl ||| t) &&& 3 = (fl &&& 3) ||| (t &&& 3) := by
  ext i; simp [Bool.and_or_distrib_right]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {io : InstOps} {cmp : LvlCmp}

theorem CtIn.withCls {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : CtIn hctx hD hX slot S Lp Rl T nn) {ops : AtomOps} : CtIn hctx hD hX slot S Lp Rl (RestSvc.withCls T C ops io cmp) nn :=
  fun ty m φ I fs hj => h ty m φ I fs hj.1

theorem arIn_withCls {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ops : AtomOps} : ArIn (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (RestSvc.withCls T C ops io cmp) :=
  fun _ _ _ _ _ hj => hj.2.ar

/-- **The service holds the caches the readers use.** -/
theorem clsIn_of (hV : EnvN (lvlSvc hctx hD hX slot S)) {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (hF : ClsFree C T) :
    ClsIn (lvlSvc hctx hD hX slot S) (RestSvc.withCls T C (lvlOps slot) io cmp) nn io cmp where
  getV ty b s I fs v h hv := ⟨_, h.colRd hv 6, h.tab.2.v v hv.1 hv.2⟩
  putV ty b s I fs v r fl h hv hfl hr := by
    have hc := h.colRd hv 6
    obtain rfl : fl = ty.col 6 v := Option.some.inj (hfl.symm.trans hc)
    have h8 : (ty.col 6 v).toNat < 256 := by
      rw [ld8_eq] at hfl
      split at hfl
      · rw [← Option.some.inj hfl, BitVec.toNat_ofNat]; omega
      · exact nomatch hfl
    have ht : (tri r).toNat < 256 := by rcases r with _ | _ | _ <;> decide
    have h8' : (ty.col 6 v ||| tri r).toNat < 256 := by
      rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (n := 8) h8 ht
    have hcl := h.tab.2.v v hv.1 hv.2
    have hbit : (ty.col 6 v ||| tri r) &&& 3 = tri r := by
      rw [or_and3]
      rcases hcl with q | ⟨r', q1, q2⟩
      · rw [q]; rcases r with _ | _ | _ <;> decide
      · obtain rfl : r = r' := by
          have hH : HC fs.atoms := hcAt_lvl (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) _ _ h.lrep
          have a1 := hr fs (.refl fs) hH _ (Nat.lt_succ_self _)
          have a2 := q2 fs (.refl fs) hH _ (Nat.lt_succ_self _)
          exact (Prod.mk.inj (Except.ok.inj (a1.symm.trans a2))).1
        rw [q1]; rcases r with _ | _ | _ <;> decide
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨Sv, F, hMa⟩ := hp.evm.mach
    obtain ⟨m', e, -, hm⟩ := hMa.putFlag hv.1 hv.2 h8'
    obtain ⟨-, v1, v2, v3⟩ := hMa.st.aux hv.1 hv.2
    obtain ⟨-, -, -, hn, -⟩ := rowW_addr (i := I.V v) (by omega)
    have ha8 := align8_toNat (rowV (I.V v) + 21)
    have hmm : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => hm a fun q => ha (by rw [q]; unfold MemoA; omega)
    have hK := h.tab.2.keep (g' := ty) (.refl fs) (fun _ => rfl) fun q hq => hmm q fun c => c.out.1 hq
    refine ⟨m', ty.putF v (ty.col 6 v ||| tri r), e, h.cache hV (fun S F cells q => ?_) (fun a ha _ => hmm a ha) ⟨rfl, rfl⟩ ?_ ⟨hF.v h.tab.1 hv.2 (by rcases r with _ | _ | _ <;> decide) hmm, ?_⟩⟩
    · obtain ⟨m2, e2, q2, -⟩ := q.putFlag hv.1 hv.2 h8'
      obtain rfl := Option.some.inj (e.symm.trans e2)
      exact q2
    · have hCo := h.cols
      have ne : ∀ {c u : Nat}, c < 6 → (ty.putF v (ty.col 6 v ||| tri r)).col c u = ty.col c u := fun hc => ite_eq_right (by omega)
      exact { hCo with
        zero := fun c u hu => (ite_eq_right (by have := hv.2; omega)).trans (hCo.zero c u hu)
        wcc := fun u r0 h1 h2 h3 => (ne (by decide)).trans (hCo.wcc u r0 h1 h2 h3)
        w := fun u r0 h1 h2 h3 => (ne (by decide)).trans (hCo.w u r0 h1 h2 h3)
        red := fun u h1 => (ne (by decide)).trans (hCo.red u h1)
        unf := fun u h1 => (ne (by decide)).trans (hCo.unf u h1)
        dom := fun u n f h1 => (ne (by decide)).trans (hCo.dom u n f h1) }
    · refine ⟨fun u hu => (ite_eq_right (by have := hv.2; omega)).trans (hK.vz u hu), fun u u0 u1 => ?_, hK.c, hK.ci, hK.ar⟩
      by_cases e : u = v
      · subst e
        refine .inr ⟨r, ?_, hr⟩
        rw [show (ty.putF u (ty.col 6 u ||| tri r)).col 6 u = _ from ite_eq_left ⟨Nat.le_refl _, rfl⟩]; exact hbit
      · rw [show (ty.putF v (ty.col 6 v ||| tri r)).col 6 u = _ from ite_eq_right fun q => e q.2]; exact hK.v u u0 u1
  getC ty b s I fs c w h hc hk hw := by
    obtain ⟨w', y, a1, a2, -, a4, a5⟩ := h.tab.2.c c hc hk
    obtain rfl := Option.some.inj (hw.symm.trans a1)
    exact ⟨a2, y, a4, a5⟩
  putC ty b s I fs c w r h hc hk hw hr := by
    obtain ⟨w', y, a1, a2, a3, a4, a5⟩ := h.tab.2.c c hc hk
    obtain rfl := Option.some.inj (hw.symm.trans a1)
    have b2 := ctA a3 (k := 2) (by decide)
    have b8 := align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at b2
    have hd : C.dom (align8 (94489280512 + w <<< (7 : Nat) + 2)) = true := by
      rw [ld8_eq] at a4
      by_cases q : C.dom (align8 (94489280512 + w <<< (7 : Nat) + 2)) = true
      · exact q
      · rw [ite_eq_right q] at a4; exact nomatch a4
    have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
    obtain ⟨m', e, h1, h2, h3, h4, -⟩ := st8_frame (C := C) (m := s.mem) (tri r + 1) hd
    have hm : ∀ a, ¬ AreaCt a → m' a = s.mem a := fun a q => h2 a fun e => q (e ▸ ha)
    have hcl := h.tab.2
    refine ⟨m', ty, e, h.cache hV (fun S F cells q => q.own_same fun a q => hm a fun c => q.elim (fun e => c.sep.1 (.inl e)) fun e => c.sep.2.1 (.inl e)) (fun a _ q => hm a q) ⟨rfl, rfl⟩
      (h.cols.keep (.refl _ _) (.refl _) (Nat.le_refl _) rfl) ⟨hF.c h.tab.1 a3 e, hcl.vz, hcl.v, fun c' hc' hk' => ?_, fun c1 c2 w1 k1 k2 k3 k4 => ?_, hcl.ar⟩⟩
    · obtain ⟨w1, y1, o1, o2, o3, o4, o5⟩ := hcl.c c' hc' hk'
      have i32 : ld32 C m' (98784247808 + nw c' <<< (2 : Nat)) = some w1 := by
        have := cxA hc'; exact (h4 _ (by omega) (by omega)).trans o1
      by_cases q : w1 = w
      · subst q
        obtain rfl := hcl.ci c c' w1 hc hc' hk hk' hw o1
        refine ⟨w1, _, i32, o2, o3, h1, .inr ⟨r, ?_, hr⟩⟩
        rcases r with _ | _ | _ <;> decide
      · refine ⟨w1, y1, i32, o2, o3, (h3 _ (ne_of_toNat ?_)).trans o4, o5⟩
        have b2' := ctA o3 (k := 2) (by decide)
        rw [show (2 : W).toNat = 2 from rfl] at b2'
        have : w1.toNat ≠ w.toNat := fun e => q (BitVec.eq_of_toNat_eq e)
        omega
    · have q1 := cxA k1; have q2 := cxA k2
      rw [h4 _ (by omega) (by omega), h4 _ (by omega) (by omega)]
      exact hcl.ci c1 c2 w1 k1 k2 k3 k4

open NM.L2 (LitOps LvlOps) in
/-- **The recursion at the proved machine**, with the comparison of levels and the reader of proof classes proved. -/
theorem whnf_tower3 {M : Nat} {li : LitOps} {lo : LvlOps} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hL : LeqIn C T)
    (hA : ArIn T) (hC : ClsIn (lvlSvc hctx hD hX slot S) T nn (lvlInst slot) cmp) (hSu : SuccRd (lvlSvc hctx hD hX slot S) T nn)
    (hLc : LitCtorAt (lvlSvc hctx hD hX slot S) T li nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T (towSb (lvlOps slot) (lvlInst slot) li lo cmp) nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      InferAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ ConvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      PrfAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      CnvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧ ChkAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) li lo cmp) nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N →
      LitAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N → WfAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N → WgAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N → MwAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      WfAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) li lo cmp) nn N :=
  whnf_tower2 hcmp hX1 hV hT hL hSu hLc hLit (fun N hN h1 h2 => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI N hN h1 h2
    exact ⟨a1, a2, a3, fastAt_of hcmp hX1 hV hT hA hC N, a4, a5⟩) hLi hMw

/-- The tables of the engine so far: the comparison's store, the constants, the classes. -/
noncomputable def tabs3 (T0 : RestSvc σ AtA) (C : Ctx) (hD : DomL C) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (slot : Nat → Nat → Nat) (cmp : LvlCmp) :
    RestSvc σ AtA := (((T0.withLeq C hD).withCt C S Lp Rl nn).withCls C (lvlOps slot) (lvlInst slot) cmp)

/-- Any tables that these writes do not touch can be extended by the three. -/
theorem tabs3_ok (hV : EnvN (lvlSvc hctx hD hX slot S)) {T0 : RestSvc σ AtA} (h1 : LeqFree T0) (h2 : ClsFree C T0) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) :
    CtIn hctx hD hX slot S Lp Rl (tabs3 T0 C hD S Lp Rl nn slot cmp) nn ∧ LeqIn C (tabs3 T0 C hD S Lp Rl nn slot cmp) ∧
      ArIn (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (tabs3 T0 C hD S Lp Rl nn slot cmp) ∧
      ClsIn (lvlSvc hctx hD hX slot S) (tabs3 T0 C hD S Lp Rl nn slot cmp) nn (lvlInst slot) cmp :=
  ⟨CtIn.withCls (ctIn_withCt _), ((leqIn_withLeq h1).withCt).withCls, arIn_withCls, clsIn_of hV ((h2.withLeq hD hd).withCt hd)⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.Mach.putFlag
#print axioms ConPanqueque.Lift.Stores.clsIn_of
#print axioms ConPanqueque.Lift.Stores.whnf_tower3
#print axioms ConPanqueque.Lift.Stores.tabs3_ok
