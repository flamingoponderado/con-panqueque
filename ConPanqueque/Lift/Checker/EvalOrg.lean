import ConPanqueque.Lift.Checker.EvalWp

/-!
# the origin of a value

The writing copy of the evaluator (`evalw` …) notes for the value of a strict application the frame and node it came from, if the value
is a spine and has no origin yet.  **`wp_org`**: that piece of the program is the model's `orgW`, and keeps the evaluator's memory.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell AtomOps Atoms orgW isAppAt)

variable {σ : Type}

/-- The value store does not read the origin column. -/
theorem _root_.ConPanqueque.Lift.Vals.ValRep.aux {C : Ctx} {m m' : W → W} {S : ValSt} (h : ValRep C m S)
    (hm : ∀ a : W, ¬ (2 ^ 32 ≤ a.toNat ∧ a.toNat < 6442450944) → m' a = m a) : ValRep C m' S := by
  have eVT : VT.toNat = 68719481216 := rfl
  have n0 := h.n0; have n1 := h.n1; have sp1 := h.sp1
  have hl1 := h.lb.hi; have hl2 := h.lnb.hi
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.two.le
  have hbf := h.idx.fits; have hba := h.idx.al
  refine { h with
    two := h.two.frame (fun a a1 a2 _ => hm a (by omega)) (fun a a1 a2 => hm a (by omega)) (fun a a1 a2 => hm a (by omega))
    idx := h.idx.frame (hm _ (by decide)) (hm _ (by decide)) (hm _ (by decide)) fun j hj => hm _ ?_
    nxt := (hm VN (by decide)).trans h.nxt
    spw := (hm SPP (by decide)).trans h.spw
    cnt := (hm _ (by decide)).trans h.cnt
    rows := fun i i1 i2 => (h.rows i i1 i2).frame (by omega) (Nat.le_refl _) sp1
      (fun a a1 a2 a3 => ld32_congr a1 (hm _ ?_)) fun a a1 a2 => hm a (by omega) }
  · have q1 := align8_toNat (slot4 S.b j)
    have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
    omega
  · rw [align8_toNat]; omega

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {I : IdMap} {fs : NM.L2.State}

/-- The state with one more origin. -/
def orgAdd (f n v : Nat) (fs : NM.L2.State) : NM.L2.State := { fs with c := { fs.c with org := (v, (f, n)) :: fs.c.org } }

theorem orgW_false (f n v : Nat) (fs : NM.L2.State) : orgW false f n v fs = fs := by unfold orgW; simp

theorem orgW_proj (wr : Bool) (f n v : Nat) (fs : NM.L2.State) : (orgW wr f n v fs).vals = fs.vals ∧ (orgW wr f n v fs).frames = fs.frames ∧
    (orgW wr f n v fs).nodes = fs.nodes ∧ (orgW wr f n v fs).atoms = fs.atoms ∧ (orgW wr f n v fs).c.ev = fs.c.ev := by
  unfold orgW; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The origin and the memo are written in either order. -/
theorem orgW_evPut (wr : Bool) (f n v f' n' v' : Nat) (fs : NM.L2.State) :
    orgW wr f n v (NM.L2.evPut f' n' v' fs) = NM.L2.evPut f' n' v' (orgW wr f n v fs) := by
  unfold orgW
  have e : isAppAt (NM.L2.evPut f' n' v' fs) v = isAppAt fs v := rfl
  rw [e]
  show (if (wr && isAppAt fs v && (NM.assoc v fs.c.org).isNone) = true then _ else _) = _
  split <;> rfl

/-- **One origin word.** -/
theorem Mach.orgPut {m m' : W → W} {S : ValSt} {F : FrSt} (h : Mach C m I S F cells nn fs ty) {f n v : Nat} (h0 : 0 < v)
    (hv : v < fs.vals.size) (hf : f < fs.frames.size) (hw : m' (auxV (I.V v)) = pair (I.F f) (I.N n))
    (ho : ∀ a, a ≠ auxV (I.V v) → m' a = m a) : Mach C m' I S F cells nn (orgAdd f n v fs) ty := by
  obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 hv
  have o : ∀ a : W, ¬ (2 ^ 32 ≤ a.toNat ∧ a.toNat < 6442450944) → m' a = m a := fun a ha => ho a (ne_of_toNat (by omega))
  have oF : ∀ a, AreaF F a → m' a = m a := fun a ha => o a fun q => h.st.sep a (.inl (by omega)) ha
  have oM : ∀ a, AreaM a → m' a = m a := fun a ha => o a fun q => by unfold AreaM at ha; omega
  exact {
    st := { h.st with val := h.st.val.aux o, fra := h.st.fra.frame oF }
    memo := h.memo.frame (fun _ _ => rfl) rfl (fun _ _ => rfl) oM fun f hf o ho => ld32_congr (h.cells.al f hf o ho) (oF _ (h.st.cell_in hf ho).2)
    inV := h.inV
    inF := h.inF
    evOK := h.evOK
    tyOK := h.tyOK
    n0 := h.n0
    v0 := h.v0
    org := ⟨fun u u0 (u1 : u < fs.vals.size) => by
        show _ = orgE I (NM.assoc u ((v, (f, n)) :: fs.c.org))
        rw [NM.assoc]
        by_cases e : v = u
        · subst e; rw [ite_eq_left rfl]; exact hw
        · rw [ite_eq_right e]
          obtain ⟨b1, b2, b3, b4⟩ := h.st.aux u0 u1
          refine (ho _ fun q => e ?_).trans (h.org.rd u u0 u1)
          have q := congrArg BitVec.toNat q
          exact (h.st.vf.ids.V_inj u0 u1 h0 hv (BitVec.eq_of_toNat_eq (by omega))).symm,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hv, hf⟩
        · exact h.org.lt p hp⟩
    col := h.col.frame h.st (fun _ _ => rfl) fun a ha => ho a (ne_of_toNat (by omega))
    pool := h.pool.frame h.st.val.sp1 fun a a5 a6 => ho a (ne_of_toNat (by omega))
    dep := h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => o a (by
      rcases ha with ha | ⟨f, hf, rfl⟩ | ha
      · omega
      · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
        obtain ⟨r0, -, -⟩ := h.st.fw_al hf
        omega
      · unfold AreaFC at ha; omega) }

/-- The tag of a value's row tells a spine. -/
theorem Mach.vapp {m : W → W} {S : ValSt} {F : FrSt} (h : Mach C m I S F cells nn fs ty) {v : Nat} (h0 : 0 < v) (hl : v < fs.vals.size) :
    ∃ t, ld8 C m (I.V v <<< (5 : Nat) + 20) = some t ∧ (t = 11 ↔ isAppAt fs v = true) := by
  obtain ⟨r, hv⟩ := NM.L2.get_of_lt hl
  have v1 := h.st.vf.ids.V_lo v h0 hl
  have hrow := h.st.val.rows (I.V v) (by omega) (h.st.vf.lt v h0 hl)
  rw [h.st.vf.row v r h0 hv] at hrow
  have hr := h.st.vf.rng v r h0 hv
  unfold isAppAt; rw [hv]
  cases r with
  | app hd as =>
    obtain ⟨p, -, -, -, -, a5, -⟩ := hrow
    exact ⟨11, a5, by simp [NM.L2.VRec.isApp]⟩
  | lit k x =>
    obtain ⟨-, -, a3, -⟩ := hrow
    refine ⟨nw k, a3, ?_⟩
    rcases ktag_lit hr.1 hr.2.1 with e | e | e | e <;> rw [e] <;> simp [NM.L2.VRec.isApp]
  | none => exact hr.elim
  | _ => obtain ⟨-, -, a3, -⟩ := hrow; exact ⟨_, a3, by simp [NM.L2.VRec.isApp]⟩

/-- **The origin write.** -/
theorem wp_org {s : St σ} (h : EvM L cells nn ty b s.mem s.ffi I fs) (hb : TopOK b) {f n v : Nat} (h0 : 0 < v) (hv : v < fs.vals.size)
    (hf : f < fs.frames.size) (hn : n < nn) {l : List W} {g : List W → List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hQ : ∀ m', EvM L cells nn ty b m' s.ffi I (orgW true f n v fs) → EvO C L.A b s.mem m' → wp (k l) (popQ g Q) X ⟨m', s.clock, s.ffi⟩) :
    wp (PM.ev (fun s => ld8 C s.mem (I.V v <<< (5 : Nat) + 20)) fun t =>
      PM.popS g ((if t = 11 then
          PM.ev (fun s => ld64 C s.mem (I.V v <<< (4 : Nat))) fun y =>
            if y = 0 then PM.upd (fun x => st64 C x (I.V v <<< (4 : Nat)) (I.F f <<< (32 : Nat) ||| I.N n)) (PM.pure (SR.norm l))
            else PM.pure (SR.norm l)
        else PM.pure (SR.norm l)).seqS k)) Q X s := by
  obtain ⟨S, F, hM⟩ := h.mach
  obtain ⟨t, t1, t2⟩ := hM.vapp h0 hv
  obtain ⟨a1, a2, a3, a4⟩ := hM.st.aux h0 hv
  have hd : C.dom (auxV (I.V v)) = true := hM.st.val.dom.lo _ (by omega) (by omega) (by omega)
  have hw := hM.org.rd v h0 hv
  have same : orgW true f n v fs = fs → wp (k l) (popQ g Q) X s := fun e => hQ s.mem (by rw [e]; exact h) (EvO.refl _ _ _ _)
  refine wp_ev (a := t) (by exact t1) (wp_popS (wp_seqS (wp_ite (fun e => ?_) fun e => wp_pure (same ?_))))
  · refine wp_ev (a := s.mem (auxV (I.V v))) (by show ld64 C s.mem (auxV (I.V v)) = _; rw [ld64, ite_eq_left hd]) ?_
    have hF := hM.idr.F_lt f hf
    have hN := hM.idr.N_lt n hn
    refine wp_ite (fun e2 => ?_) fun e2 => wp_pure (same ?_)
    · have hnone : NM.assoc v fs.c.org = none := by
        cases ha : NM.assoc v fs.c.org with
        | none => rfl
        | some p =>
          rw [hw, ha] at e2
          have hp : _ ∧ 2147483648 < (I.F p.1).toNat ∧ _ := hM.st.fr_id (hM.org.lt _ (assoc_in ha)).2
          have hlt := hM.idr.F_lt _ (hM.org.lt _ (assoc_in ha)).2
          have e3 : (I.F p.1 <<< (32 : Nat)).toNat = 0 := by
            have q := congrArg BitVec.toNat (show I.F p.1 <<< (32 : Nat) ||| I.N p.2 = 0 from e2)
            rw [BitVec.toNat_or, show (0 : W).toNat = 0 from rfl] at q
            exact Nat.eq_zero_of_le_zero (q ▸ Nat.left_le_or)
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at e3
          omega
      have e3 : orgW true f n v fs = orgAdd f n v fs := by
        unfold orgW; rw [t2.mp e, hnone]; rfl
      obtain ⟨m', g1, g2, g3, g4⟩ := st64_frame (C := C) (m := s.mem) (a := auxV (I.V v)) (pair (I.F f) (I.N n)) hd
      have hM' := hM.orgPut h0 hv hf g2 g4
      have hg : Grow fs (orgAdd f n v fs) := Grow.of_eq rfl rfl
      obtain ⟨q1, q2⟩ := h.step (φ' := s.ffi) hb ⟨S, F, hM'⟩ (IdExt.refl _ _) hg rfl rfl rfl rfl
        (h.frc.frame (IdExt.refl _ _) hg fun a ha => g4 a (ne_of_toNat (by unfold AreaC at ha; omega))) (SameF.refl _)
        fun a ha _ => g4 a fun q => ha (.inl (.inl (by rw [q]; omega)))
      exact wp_upd (m := m') (by exact g1) (wp_pure (hQ m' (by rw [e3]; exact q1) q2))
    · unfold orgW
      rw [hw] at e2
      cases ha : NM.assoc v fs.c.org with
      | none => rw [ha] at e2; exact absurd rfl e2
      | some p => simp
  · unfold orgW
    have : isAppAt fs v = false := by
      cases h : isAppAt fs v with
      | false => rfl
      | true => exact absurd (t2.mpr h) e
    simp [this]

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.wp_org
