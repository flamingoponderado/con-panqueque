import ConPanqueque.V.EApp2
import ConPanqueque.V.ProbeA2
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# A probe-only fast path in front of `internApp`

`probeTwoA` is `internTwoA` with each tier's grow-then-intern replaced by its probe (`probeA2K`, the key in registers): it looks the key
up where `twoTier` would (`twoFind`) and returns the handle on a hit, falling through unchanged on a
miss. `fastApp` stores the key, sets the tier locals, and runs `probeTwoA`. Its hit is the store's
`find?` (`twoFind_app`), so a hit answers `internAppE` without moving the store.
-/

namespace ConPanqueque.V

def probeTwoA : ProgHOL 64 :=
  .ite (vv lOn)
    (.seq (.ite (vv lSk) .skip (withGeoS lPg probeA2K)) (withGeoS lSg probeA2K))
    (withGeoS lPg probeA2K)

/-- Where `twoTier` finds `x` without inserting. -/
def twoFind {α ι δ : Type} [BEq α] [Hashable α] (P Sc : Tbl α ι δ) (on sk : Bool) (x : α) : Option ι :=
  match (if on && sk then none else P.find? x) with
  | some h => some h
  | none => if on then Sc.find? x else none

theorem twoFind_app (st : EStore) (f a : EIdx) :
    twoFind st.pers.apps st.scr.apps st.scratchOn (EStore.eViewHasScratchChild (.app f a)) ⟨f, a⟩ =
      st.find? (.app f a) := by
  simp only [twoFind, EStore.find?, EStore.persFindMaybe, ETables.find?]
  cases st.scratchOn <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;>
    cases st.pers.apps.find? ⟨f, a⟩ <;> cases EStore.eViewHasScratchChild (.app f a) <;> rfl

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- What `probeTwoA` guarantees: memory and the fixed parts unchanged; a stop, a hit returning
`twoFind`'s handle, or a miss with every local unchanged. -/
def PResT (t : PanSemStateFiniteExact 64 σ) (hwd : ι → BitVec 64) (o : Option ι)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨ (r.2.memory = t.memory ∧ r.2.memaddrs = t.memaddrs ∧ r.2.code = t.code ∧ r.2.globals = t.globals ∧
    r.2.topAddr = t.topAddr ∧
    ((∃ h, o = some h ∧ r.1 = some (.returned (.val (.word (hwd h))))) ∨
     (o = none ∧ r.1 = none ∧ ∀ y, r.2.locals.lookup y = t.locals.lookup y)))

omit [LawfulBEq α] [DecidableEq α] in
theorem presT_of_presV {t : PanSemStateFiniteExact 64 σ} {hwd : ι → BitVec 64} {tb : Tbl α ι δ} {x : α}
    {o : Option ι} {r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ}
    (ho : o = tb.find? x) (h : PResV [] t hwd tb x r) : PResT t hwd o r := by
  rcases h with h | ⟨m, d, c, g, ta, ⟨h, hf, hr⟩ | ⟨hf, hr, hfr⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, d, c, g, ta, Or.inl ⟨h, ho.trans hf, hr⟩⟩
  · exact Or.inr ⟨m, d, c, g, ta, Or.inr ⟨ho.trans hf, hr, fun y => hfr y (List.not_mem_nil)⟩⟩

theorem probeTwoA_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (bp bs : BitVec 64) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = bp + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = bs + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (P Sc : Tbl α ι δ) (gp gs : VGeo)
    (rp : List α) (dp : List (BitVec 64 × BitVec 64)) (sp : List Nat) (hup : Nat)
    (rs : List α) (ds : List (BitVec 64 × BitVec 64)) (ss : List Nat) (hus : Nat)
    (on sk : Bool) (x : α) (K Gp Gs : BitVec 64)
    (hcp : gp.cap < 2 ^ 30) (hcip : gp.cap ≤ icap) (hcs : gs.cap < 2 ^ 30) (hcis : gs.cap ≤ icap)
    (hP : TierRepV t enc dW gp P rp dp sp hup mkP) (hS : TierRepV t enc dW gs Sc rs ds ss hus mkS)
    (hdp : DescV t Gp gp bp) (hds : DescV t Gs gs bs)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61) (d2 dfv dav : BitVec 64)
    (hin : InputsA t K (enc x).length d2 dfv dav)
    (hpg : t.locals.lookup lPg = some (.val (.word Gp))) (hsg : t.locals.lookup lSg = some (.val (.word Gs)))
    (hon : t.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : t.locals.lookup lSk = some (.val (.word (if sk then 1 else 0))))
    (h2 : ∀ y, (enc y).length = 2) (hKWp : KA t gp) (hKWs : KA t gs) :
    PResT t hwd (twoFind P Sc on sk x) (evaluateHOLFiniteState t probeTwoA) := by
  have hpgn : lPg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  have hsgn : lSg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  unfold probeTwoA; rw [ite_word t _ _ _ _ (eval_vv t lOn _ hon)]
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    refine presT_of_presV ?_ (probeA2_run t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x K Gp lPg hcp hcip hP
      hdp hpg hpgn hK hin.k h2 hKWp)
    simp only [twoFind, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases P.find? x <;> rfl
  · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    -- the scratch tier's probe from a state that agrees with `t`
    have scr : ∀ (u : PanSemStateFiniteExact 64 σ), u.memory = t.memory → u.memaddrs = t.memaddrs →
        u.code = t.code → u.globals = t.globals → u.topAddr = t.topAddr →
        (∀ y, u.locals.lookup y = t.locals.lookup y) →
        PResT t hwd (Sc.find? x) (evaluateHOLFiniteState u (withGeoS lSg probeA2K)) := by
      intro u m dd c g ta hl
      have hSu : TierRepV u enc dW gs Sc rs ds ss hus mkS := tierRepV_frame hS (fun b _ => by rw [m]) dd
      rcases probeA2_run u enc dW hwd mkS bs icap hmkS hinj Sc rs ds ss hus gs x K Gs lSg hcs hcis hSu
          (fun k hk => by rw [m, dd]; exact hds k hk) (by rw [hl]; exact hsg) hsgn
          (fun k hk => by rw [m, dd]; exact hK k hk) (by rw [hl]; exact hin.k)
          h2 (ka_congr hKWs (fun c => by rw [m]) dd) with
        h | ⟨m1, d1, c1, g1, ta1, ⟨h, hf, hr⟩ | ⟨hf, hr, hfr⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨m1.trans m, d1.trans dd, c1.trans c, g1.trans g, ta1.trans ta, Or.inl ⟨h, hf, hr⟩⟩
      · exact Or.inr ⟨m1.trans m, d1.trans dd, c1.trans c, g1.trans g, ta1.trans ta,
          Or.inr ⟨hf, hr, fun y => (hfr y List.not_mem_nil).trans (hl y)⟩⟩
    have eite := ite_word t (vv lSk) .skip (withGeoS lPg probeA2K) _ (eval_vv t lSk _ hsk)
    cases sk
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at eite
      rcases probeA2_run t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x K Gp lPg hcp hcip hP hdp hpg hpgn
          hK hin.k h2 hKWp with hs | ⟨m1, d1, c1, g1, ta1, ⟨h, hf, hr⟩ | ⟨hf, hr, hfr⟩⟩
      · exact Or.inl (seq_stop _ _ _ (by rw [eite]; exact hs))
      · rw [seq_abort _ _ _ _ (by rw [eite]; exact hr), eite]
        refine Or.inr ⟨m1, d1, c1, g1, ta1, Or.inl ⟨h, ?_, hr⟩⟩
        simp only [twoFind, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hf]
      · generalize hq : evaluateHOLFiniteState t (withGeoS lPg probeA2K) = q at hr hfr m1 d1 c1 g1 ta1 eite
        obtain ⟨q1, u⟩ := q
        simp only at hr; subst hr
        rw [seq_normal _ eite]
        have e : twoFind P Sc true false x = Sc.find? x := by
          simp only [twoFind, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hf]
        rw [e]
        exact scr u m1 d1 c1 g1 ta1 (fun y => hfr y List.not_mem_nil)
    · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true] at eite
      rw [seq_normal _ (eite.trans (skip_evalV t))]
      have e : twoFind P Sc true true x = Sc.find? x := by simp [twoFind]
      rw [e]
      exact scr t rfl rfl rfl rfl rfl (fun _ => rfl)

end

/-- Key words to the buffer, the tier locals, then the probe-only two-tier lookup. -/
def fastApp : ProgHOL 64 :=
  .seq (.store (vv lKb) (vv lEf))
  (.seq (.store (.op .add [vv lKb, .const 8]) (vv lEa))
  (.seq (.assign .local lSk (.cmp .notEqual
      (.op .or [.shift .lsr (vv lEf) (.const 31), .shift .lsr (vv lEa) (.const 31)]) (.const 0)))
  (.seq (.assign .local lFl (vv lFle))
  (.seq (.assign .local lOn (.load .one (vv lFl)))
  (.seq (.assign .local lPg (descK 13 0))
  (.seq (.assign .local lSg (descK 13 1))
  (.seq (.assign .local lK (vv lKb))
  (.seq (.assign .local lL (.const (BitVec.ofNat 64 2))) probeTwoA))))))))

section
variable {σ : Type}

/-- The memory after the two key stores. -/
def kbMem (t : PanSemStateFiniteExact 64 σ) (KB : BitVec 64) (f a : EIdx) : BitVec 64 → HolWordLab 64 :=
  fun c => if c = KB + 8 then .word (Enc.idxW a) else if c = KB then .word (Enc.idxW f) else t.memory c

theorem fastApp_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout)
    (FLn FLl FLs FLe KB : BitVec 64) (st : EStore) (f a : EIdx)
    (hR : SRep t L FLn FLl FLs FLe st) (hS : SepK L FLn FLl FLs FLe KB 2 13)
    (hkbd : t.memaddrs KB ∧ t.memaddrs (KB + 8)) (hkb8 : KB ≠ KB + 8)
    (hb0 : L.base 13 0 = (0 : UInt32).toUInt64.toBitVec * 2147483648 + 1073741824)
    (hb1 : L.base 13 1 = (1 : UInt32).toUInt64.toBitVec * 2147483648 + 1073741824)
    (lkb : t.locals.lookup lKb = some (.val (.word KB)))
    (lef : t.locals.lookup lEf = some (.val (.word (Enc.idxW f))))
    (lea : t.locals.lookup lEa = some (.val (.word (Enc.idxW a))))
    (ldir : t.locals.lookup lDir = some (.val (.word L.DIR)))
    (lfle : t.locals.lookup lFle = some (.val (.word FLe)))
    (hw : ∀ y, y ∈ bin2Scratch → ∃ w, t.locals.lookup y = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t fastApp).1 ∨
      ((evaluateHOLFiniteState t fastApp).2.memory = kbMem t KB f a ∧
        (evaluateHOLFiniteState t fastApp).2.memaddrs = t.memaddrs ∧
        (evaluateHOLFiniteState t fastApp).2.code = t.code ∧
        (evaluateHOLFiniteState t fastApp).2.globals = t.globals ∧
        (evaluateHOLFiniteState t fastApp).2.topAddr = t.topAddr ∧
        ((∃ h, st.find? (.app f a) = some h ∧
            (evaluateHOLFiniteState t fastApp).1 = some (.returned (.val (.word (Enc.idxW h))))) ∨
          ((evaluateHOLFiniteState t fastApp).1 = none ∧
            (∀ y, y ∉ bin2Scratch → (evaluateHOLFiniteState t fastApp).2.locals.lookup y = t.locals.lookup y) ∧
            (∀ y, y ∈ bin2Scratch → ∃ w, (evaluateHOLFiniteState t fastApp).2.locals.lookup y = some (.val (.word w)))))) := by
  have KB0 : KB + BitVec.ofNat 64 (8 * 0) = KB := by simp
  have KB1 : KB + BitVec.ofNat 64 (8 * 1) = KB + 8 := rfl
  have flne : ∀ F, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → F ≠ KB ∧ F ≠ KB + 8 := fun F hF => by
    have h0 := (hS.fls F hF).2.2 0 (by decide); have h1 := (hS.fls F hF).2.2 1 (by decide)
    rw [KB0] at h0; rw [KB1] at h1; exact ⟨h0, h1⟩
  have dscne : ∀ k tier m, k < 19 → tier < 2 → m < 8 →
      descAddr L k tier + BitVec.ofNat 64 (8 * m) ≠ KB ∧ descAddr L k tier + BitVec.ofNat 64 (8 * m) ≠ KB + 8 :=
    fun k tier m h1 h2 h3 => by
      have a0 := (hS.dsc k tier m h1 h2 h3).2.2 0 (by decide); have a1 := (hS.dsc k tier m h1 h2 h3).2.2 1 (by decide)
      rw [KB0] at a0; rw [KB1] at a1; exact ⟨a0, a1⟩
  have kbo : ∀ k tier, k < 19 → tier < 2 → ¬ inR (L.geo k tier) KB ∧ ¬ inR (L.geo k tier) (KB + 8) := fun k tier h1 h2 => by
    have a0 := hS.kbo 0 k tier (by decide) h1 h2; have a1 := hS.kbo 1 k tier (by decide) h1 h2
    rw [KB0] at a0; rw [KB1] at a1; exact ⟨a0, a1⟩
  unfold fastApp
  rw [seq_normal _ (store_word t (vv lKb) (vv lEf) KB (Enc.idxW f) (eval_vv t lKb _ lkb) (eval_vv t lEf _ lef) hkbd.1)]
  let t1 : PanSemStateFiniteExact 64 σ := { t with memory := fun c => if c = KB then .word (Enc.idxW f) else t.memory c }
  rw [seq_normal _ (store_word t1 _ (vv lEa) (KB + 8) (Enc.idxW a)
    (eval_add2 t1 _ _ _ _ (eval_vv t1 lKb _ lkb) (eval_const t1 8)) (eval_vv t1 lEa _ lea) hkbd.2)]
  let t2 : PanSemStateFiniteExact 64 σ :=
    { t1 with memory := fun c => if c = KB + 8 then .word (Enc.idxW a) else t1.memory c }
  have m2 : ∀ c, c ≠ KB → c ≠ KB + 8 → t2.memory c = t.memory c := by
    intro c h1 h2; show (if c = KB + 8 then _ else if c = KB then _ else _) = _; rw [ite_eq_right h2, ite_eq_right h1]
  have hR2 : SRep t2 L FLn FLl FLs FLe st := srep_frame hR
    ⟨m2 _ (flne _ (Or.inl rfl)).1 (flne _ (Or.inl rfl)).2, m2 _ (flne _ (Or.inr (Or.inl rfl))).1 (flne _ (Or.inr (Or.inl rfl))).2,
      m2 _ (flne _ (Or.inr (Or.inr (Or.inl rfl)))).1 (flne _ (Or.inr (Or.inr (Or.inl rfl)))).2,
      m2 _ (flne _ (Or.inr (Or.inr (Or.inr rfl)))).1 (flne _ (Or.inr (Or.inr (Or.inr rfl)))).2⟩ rfl
    (fun k tier h1 h2 => ⟨fun m hm => m2 _ (dscne k tier m h1 h2 hm).1 (dscne k tier m h1 h2 hm).2,
      fun c hc => m2 c (fun e => (kbo k tier h1 h2).1 (e ▸ hc)) (fun e => (kbo k tier h1 h2).2 (e ▸ hc))⟩)
  have W : ∀ y, y ∈ bin2Scratch → ∃ w, t2.locals.lookup y = some (.val (.word w)) := hw
  obtain ⟨wsk, hwsk⟩ := W lSk (by decide)
  rw [seq_normal _ (ConsLoop.assign_local t2 lSk _ _ wsk (eval_sk2 t2 lEf lEa f a lef lea) hwsk)]
  let u0 := setVarHOLFinite lSk (.val (.word (if (if f.isPersistent then !a.isPersistent else true) then 1 else 0))) t2
  obtain ⟨wf, hwf⟩ := W lFl (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u0 lFl _ FLe wf (eval_vv u0 lFle _ (by lk [u0]; exact lfle)) (by lk [u0]; exact hwf))]
  let u1 := setVarHOLFinite lFl (.val (.word FLe)) u0
  have hld : @evalHOLExact 64 σ _ u1.toExact (fun x => Classical.propDecidable (u1.memaddrs x)) (.load .one (vv lFl)) =
      some (.val (.word (if st.scratchOn then 1 else 0))) := by
    rw [eval_load_word u1 _ _ (eval_vv u1 lFl _ (lookup_setVar_same _ _ _)) hR2.e.fl.1]
    show some (ValueHOL.val (t2.memory FLe)) = _; rw [hR2.e.fl.2]
  obtain ⟨wo, hwo⟩ := W lOn (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u1 lOn _ _ wo hld (by lk [u1, u0]; exact hwo))]
  let u2 := setVarHOLFinite lOn (.val (.word (if st.scratchOn then 1 else 0))) u1
  have dir2 : u2.locals.lookup lDir = some (.val (.word L.DIR)) := by lk [u2, u1, u0]; exact ldir
  obtain ⟨wp, hwp⟩ := W lPg (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u2 lPg (descK 13 0) (descAddr L 13 0) wp
    (by unfold descK; exact eval_add2 u2 _ _ _ _ (eval_vv u2 lDir _ dir2) (eval_const u2 _)) (by lk [u2, u1, u0]; exact hwp))]
  let u3 := setVarHOLFinite lPg (.val (.word (descAddr L 13 0))) u2
  obtain ⟨wg, hwg⟩ := W lSg (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u3 lSg (descK 13 1) (descAddr L 13 1) wg
    (by unfold descK; exact eval_add2 u3 _ _ _ _ (eval_vv u3 lDir _ (by lk [u3]; exact dir2)) (eval_const u3 _))
    (by lk [u3, u2, u1, u0]; exact hwg))]
  let u4 := setVarHOLFinite lSg (.val (.word (descAddr L 13 1))) u3
  obtain ⟨wk, hwk⟩ := W lK (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u4 lK _ KB wk (eval_vv u4 lKb _ (by lk [u4, u3, u2, u1, u0]; exact lkb))
    (by lk [u4, u3, u2, u1, u0]; exact hwk))]
  let u5 := setVarHOLFinite lK (.val (.word KB)) u4
  obtain ⟨wl, hwl'⟩ := W lL (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u5 lL _ (BitVec.ofNat 64 2) wl (eval_const u5 _) (by lk [u5, u4, u3, u2, u1, u0]; exact hwl'))]
  let u6 := setVarHOLFinite lL (.val (.word (BitVec.ofNat 64 2))) u5
  have hR6 : SRep u6 L FLn FLl FLs FLe st := srep_frame hR2 ⟨rfl, rfl, rfl, rfl⟩ rfl
    (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  have back6 : ∀ y, y ∉ bin2Scratch → u6.locals.lookup y = t.locals.lookup y := by
    intro y hy
    have n : ∀ z, z ∈ bin2Scratch → y ≠ z := fun z hz e => hy (e ▸ hz)
    lk [u6, u5, u4, u3, u2, u1, u0]
    rw [lookup_setVar_other _ _ (n lL (by decide)), lookup_setVar_other _ _ (n lK (by decide)),
      lookup_setVar_other _ _ (n lSg (by decide)), lookup_setVar_other _ _ (n lPg (by decide)),
      lookup_setVar_other _ _ (n lOn (by decide)), lookup_setVar_other _ _ (n lFl (by decide)),
      lookup_setVar_other _ _ (n lSk (by decide))]
  have W6 : ∀ y, y ∈ bin2Scratch → ∃ w, u6.locals.lookup y = some (.val (.word w)) := by
    intro y hy
    by_cases e1 : y = lL
    · subst e1; exact ⟨_, lookup_setVar_same _ _ _⟩
    by_cases e2 : y = lK
    · subst e2; exact ⟨_, by lk [u6, u5]; rfl⟩
    by_cases e3 : y = lSg
    · subst e3; exact ⟨_, by lk [u6, u5, u4]; rfl⟩
    by_cases e4 : y = lPg
    · subst e4; exact ⟨_, by lk [u6, u5, u4, u3]; rfl⟩
    by_cases e5 : y = lOn
    · subst e5; exact ⟨_, by lk [u6, u5, u4, u3, u2]; rfl⟩
    by_cases e6 : y = lFl
    · subst e6; exact ⟨_, by lk [u6, u5, u4, u3, u2, u1]; rfl⟩
    by_cases e7 : y = lSk
    · subst e7; exact ⟨_, by lk [u6, u5, u4, u3, u2, u1, u0]; rfl⟩
    obtain ⟨w, hw'⟩ := W y hy
    refine ⟨w, ?_⟩
    rw [show u6.locals.lookup y = t2.locals.lookup y by
      show (setVarHOLFinite lL _ u5).locals.lookup y = _
      rw [lookup_setVar_other _ _ e1, lookup_setVar_other _ _ e2, lookup_setVar_other _ _ e3,
        lookup_setVar_other _ _ e4, lookup_setVar_other _ _ e5, lookup_setVar_other _ _ e6,
        lookup_setVar_other _ _ e7]]
    exact hw'
  obtain ⟨⟨hD0, hc0, rp, dp, sp, hup, hP'⟩, hKW0, -⟩ := hR6.e.p4
  obtain ⟨⟨hD1, hc1, rs, ds, ss, hus, hS'⟩, hKW1, -⟩ := hR6.e.s4
  have hK6 : Words u6 KB (Enc.encApp ⟨f, a⟩) := by
    intro j hj
    have hj2 : j < 2 := by simpa [Enc.encApp] using hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨by rw [KB0]; exact hkbd.1, ?_⟩
      rw [KB0]; show (if KB = KB + 8 then _ else if KB = KB then _ else _) = _; simp [hkb8, Enc.encApp]
    · refine ⟨by rw [KB1]; exact hkbd.2, ?_⟩
      rw [KB1]; show (if KB + 8 = KB + 8 then _ else _) = _; simp [Enc.encApp]
  obtain ⟨vdv, hdv⟩ := W6 lDv (by decide)
  obtain ⟨vdv2, hdv2⟩ := W6 lDv2 (by decide)
  obtain ⟨vdf, hdf⟩ := W6 lDfv (by decide)
  obtain ⟨vda, hda⟩ := W6 lDav (by decide)
  have h2 : ∀ y : AppNode, (Enc.encApp y).length = 2 := fun y => rfl
  have T := probeTwoA_spec u6 Enc.encApp dZ Enc.idxW (mkW 0) (mkW 1) (L.base 13 0) (L.base 13 1) (2 ^ 30)
    (fun i hi => by rw [hb0]; exact idxW_mkW 0 (by decide) i hi)
    (fun i hi => by rw [hb1]; exact idxW_mkW 1 (by decide) i hi) Enc.encApp_inj
    st.pers.apps st.scr.apps (L.geo 13 0) (L.geo 13 1) rp dp sp hup rs ds ss hus
    st.scratchOn (if f.isPersistent then !a.isPersistent else true) ⟨f, a⟩ KB (descAddr L 13 0) (descAddr L 13 1)
    hc0 (Nat.le_trans (hS.cap 0 (by decide)) (by decide)) hc1 (Nat.le_trans (hS.cap 1 (by decide)) (by decide))
    hP' hS' hD0 hD1 hK6 (by rw [h2]; decide) vdv2 vdf vda
    ⟨by lk [u6, u5], by lk [u6]; rfl, ⟨vdv, hdv⟩, hdv2, hdf, hda⟩
    (by lk [u6, u5, u4, u3]) (by lk [u6, u5, u4]) (by lk [u6, u5, u4, u3, u2]) (by lk [u6, u5, u4, u3, u2, u1, u0]) h2 hKW0 hKW1
  rw [show twoFind st.pers.apps st.scr.apps st.scratchOn (if f.isPersistent then !a.isPersistent else true) ⟨f, a⟩ =
      st.find? (.app f a) from twoFind_app st f a] at T
  rcases T with hs | ⟨m, d, c, g, ta, ⟨h, hf, hr⟩ | ⟨hf, hr, hl⟩⟩
  · exact Or.inl hs
  · exact Or.inr ⟨m, d, c, g, ta, Or.inl ⟨h, hf, hr⟩⟩
  · exact Or.inr ⟨m, d, c, g, ta, Or.inr ⟨hr, fun y hy => (hl y).trans (back6 y hy),
      fun y hy => by rw [hl y]; exact W6 y hy⟩⟩

end

end ConPanqueque.V
