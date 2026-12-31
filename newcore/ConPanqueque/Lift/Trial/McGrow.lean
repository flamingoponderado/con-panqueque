import ConPanqueque.Lift.Trial.McLists

/-!
# Trial: the memo tables grow

**`MW.shPut`**, **`MW.vcPut`**: a word of the machine's tables is written.  **`grow_wp`** (`m_grow`): the rows of the first slots go to their places in the whole table.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo slot uses Val)

variable {σ : Type}

section
variable {C : Ctx} {p : MSt} {mp : Nat} {ep sh : W} {m m' : W → W} {I : IdMap} {s : State}

/-- The tables are written for the whole range of hash values. -/
theorem MW.shPut (h : MW C p mp ep sh m I s) (hwf : s.WF) (h1 : m' MSHc = 46) (hm : ∀ q, q ≠ MSHc → m' q = m q) : MW C p mp ep 46 m' I s := by
  have hhi := h.hi
  have eS := MSHc_nat
  have e1 : MEPc.toNat = 68719479304 := rfl
  have e2 : MDc.toNat = 68719479312 := rfl
  have e4 : MTNc.toNat = 68719479416 := rfl
  have r : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q fun e => by rw [e] at a; omega
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by
    unfold ld64; rw [hm c fun x => ?_]
    rw [x] at hc; rcases hc with q | q | q <;> exact absurd (congrArg BitVec.toNat q) (by omega)
  refine ⟨h.fix.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega)) (g _ (.inr (.inr rfl)))
      (fun j hj => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega),
    (g _ (.inl rfl)).trans h.epc, ld64_new h.shc h1, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, .inl rfl,
    ⟨fun k hk => by rw [show ld64 C m' (nbA k) = _ from mr64 r (by omega) (by omega) (by omega)]; exact h.old.nb k hk,
      fun k hk => by rw [show ld64 C m' (mtA k) = _ from mr64 r (by omega) (by omega) (by omega)]; exact h.old.mt k hk,
      fun k hk => by rw [show ld64 C m' (vcA (2 * k)) = _ from mr64 r (by omega) (by omega) (by omega)]; exact h.old.vc k hk⟩,
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r (by omega) (by omega) (by omega) (by omega) (by omega),
    h.dyn.mono (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf (fun j hj => mr64 r (by omega) (by omega) (by omega)) (fun j hj => mr64 r (by omega) (by omega) (by omega)) fun j hj => mr64 r (by omega) (by omega) (by omega)⟩

/-- A slot of the table of weak head normal forms. -/
theorem MW.vcPut (h : MW C p mp ep sh m I s) (hwf : s.WF) {j : Nat} (hj : j < 2 ^ 18) {w r : W} (hw : w.toNat / 2 ^ 32 ≤ ep.toNat / 2 ^ 32)
    (ho : InEp ep w → ∃ v R, VOK s v ∧ w.toNat % 2 ^ 32 = (I.V v).toNat ∧ RefM p I s r R ∧ Fact s (absV s v) R)
    (h1 : m' (vcA (2 * j)) = w) (h2 : m' (vcA (2 * j + 1)) = r) (hm : ∀ q, q ≠ vcA (2 * j) → q ≠ vcA (2 * j + 1) → m' q = m q) : MW C p mp ep sh m' I s := by
  have hhi := h.hi
  have ea := vcA_nat (j := 2 * j) (by omega)
  have eb := vcA_nat (j := 2 * j + 1) (by omega)
  have r1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 271925116928 → m' q = m q := fun q a b => hm q (fun e => by rw [e] at b; omega) fun e => by rw [e] at b; omega
  have r2 : ∀ q : W, 272193552384 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q (fun e => by rw [e] at a; omega) fun e => by rw [e] at a; omega
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    have e4 : MTNc.toNat = 68719479416 := rfl
    unfold ld64; rw [hm c (fun x => ?_) fun x => ?_]
    · rw [← x] at ea; rcases hc with rfl | rfl | rfl | rfl <;> omega
    · rw [← x] at eb; rcases hc with rfl | rfl | rfl | rfl <;> omega
  have vc : ∀ k, k < 2 ^ 19 → k ≠ 2 * j → k ≠ 2 * j + 1 → ld64 C m' (vcA k) = ld64 C m (vcA k) := fun k hk c1 c2 => by
    have := vcA_nat hk
    unfold ld64; rw [hm _ (fun e => c1 ?_) fun e => c2 ?_]
    · have := congrArg BitVec.toNat e; omega
    · have := congrArg BitVec.toNat e; omega
  obtain ⟨w0, r0, q0, q1, -⟩ := h.dyn.vc j hj
  have qn : ld64 C m' (vcA (2 * j)) = some w := ld64_new q0 h1
  have qr : ld64 C m' (vcA (2 * j + 1)) = some r := ld64_new q1 h2
  refine ⟨h.fix.mono (.refl s) hwf (fun _ _ => rfl) (fun c hc => mr8 r2 (by omega) (by omega) (by omega) (by omega)) (fun j hj => mr64 r2 (by omega) (by omega) (by omega))
      (fun j k hj h1 h2 h3 => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) (g _ (.inr (.inr (.inr rfl))))
      (fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega),
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr (.inl rfl)))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    ⟨fun k hk => by rw [show ld64 C m' (nbA k) = _ from mr64 r1 (by omega) (by omega) (by omega)]; exact h.old.nb k hk,
      fun k hk => by rw [show ld64 C m' (mtA k) = _ from mr64 r1 (by omega) (by omega) (by omega)]; exact h.old.mt k hk, fun k hk => ?_⟩,
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨fun k hk => by rw [show ld64 C m' (nbA k) = _ from mr64 r1 (by omega) (by omega) (by omega)]; exact h.dyn.nb k hk,
      fun k hk => by rw [show ld64 C m' (mtA k) = _ from mr64 r1 (by omega) (by omega) (by omega)]; exact h.dyn.mt k hk, fun k hk => ?_⟩⟩
  · by_cases c : k = j
    · subst c; exact ⟨_, qn, hw⟩
    · rw [vc _ (by omega) (by omega) (by omega)]; exact h.old.vc k hk
  · by_cases c : k = j
    · subst c; exact ⟨_, _, qn, qr, ho⟩
    · rw [vc _ (by omega) (by omega) (by omega), vc _ (by omega) (by omega) (by omega)]; exact h.dyn.vc k hk

/-- No word 0 is of an epoch. -/
theorem MW.zero_ep (h : MW C p mp ep sh m I s) : ¬ InEp ep 0 := fun e => by
  unfold InEp at e
  have h1 := h.ep1
  refine h.ep0 (BitVec.eq_of_toNat_eq ?_)
  rw [show (0 : W).toNat = 0 from rfl] at e ⊢; omega
end

theorem sh46 (x : W) : (x >>> (46 : Nat)).toNat < 2 ^ 18 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega

theorem mtA_of {x : W} (h : x.toNat < 2 ^ 18) : (271656681472 : W) + x <<< (3 : Nat) = mtA x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [mtA_nat h, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (271656681472 : W).toNat = 271656681472 from rfl]; omega

theorem vcA_of {x : W} (h : x.toNat < 2 ^ 18) : (271925116928 : W) + x <<< (4 : Nat) = vcA (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [vcA_nat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (271925116928 : W).toNat = 271925116928 from rfl]; omega

theorem vcA_8 {j : Nat} (h : j < 2 ^ 18) : vcA (2 * j) + 8 = vcA (2 * j + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [vcA_nat (by omega), BitVec.toNat_add, vcA_nat (by omega), show (8 : W).toNat = 8 from rfl]; omega

/-- The object that a word names. -/
theorem low30 {w : W} {i : Nat} (h : w.toNat % 2 ^ 32 = 2 ^ 30 + i) (hi : i < 2 ^ 29) : (265214230528 : W) + (w &&& 1073741823) <<< (3 : Nat) = MA i 0 := by
  have e : w &&& 1073741823 = nw i := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (1073741823 : W).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega)
  rw [e, MA_zero hi]

/-- The words of a row that the key is made of. -/
theorem ObjOK.key {C : Ctx} {p : MSt} {m : W → W} {I : IdMap} {s : State} {i : Nat} {e : MEnt} (h : ObjOK C p m I s i e) (hr : (∃ S tr, e.obj = .row S tr) ∨ ∃ V, e.obj = .crow V) :
    ∃ as : List W, ld32 C m (MA i 4) = some (nw as.length) ∧ WordsM C m i 5 as ∧ 5 + as.length ≤ 2 * e.sz := by
  obtain ⟨o, z⟩ := e
  rcases hr with ⟨S, tr, rfl⟩ | ⟨V, rfl⟩
  · obtain ⟨c, ls, r, as, Ds, -, -, -, -, a5, a6, -, -, -, a10, -⟩ := h
    exact ⟨as, a5, a6, a10⟩
  · obtain ⟨n, ii, l, r, as, -, -, -, a5, a6, -, -, -, a10, -⟩ := h
    exact ⟨as, a5, a6, a10⟩

/-- What `m_grow` may write. -/
def GrowW (q : W) : Prop := (271656681472 ≤ q.toNat ∧ q.toNat < 272193552384) ∨ q = MSHc

theorem GrowW.mt {j : Nat} (h : j < 2 ^ 18) : GrowW (mtA j) := .inl (by rw [mtA_nat h]; omega)
theorem GrowW.vc {j : Nat} (h : j < 2 ^ 19) : GrowW (vcA j) := .inl (by rw [vcA_nat h]; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : MSt} {mp : Nat} {ep sh : W} {I : IdMap} {fs : State} {s : St σ}

/-- **`m_grow`** -/
theorem grow_wp (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (hwf : fs.WF) (hW : MW C p mp ep sh s.mem I fs) (hh : KeepOk s.ffi hugeName) (a : W) :
    wp (Nm.l_m_grow C a) (fun w s' => SameF s.ffi s'.ffi ∧ (∃ j, j < 2 ^ 18 ∧ w = mtA j) ∧ MW C p mp ep 46 s'.mem I fs ∧ ∀ q, ¬ GrowW q → s'.mem q = s.mem q) X s := by
  have hhi := hW.hi
  have dmt : ∀ {j : Nat}, j < 2 ^ 18 → C.dom (mtA j) = true := fun {j} h => by have := mtA_nat h; exact hdom _ (by omega) (by omega) (by omega)
  have dvc : ∀ {j : Nat}, j < 2 ^ 19 → C.dom (vcA j) = true := fun {j} h => by have := vcA_nat h; exact hdom _ (by omega) (by omega) (by omega)
  unfold Nm.l_m_grow
  show wp (Nm.s_m_grow C _).1 _ _ _
  dsimp only [Nm.s_m_grow]
  have b1 : MapB C 271656681472 (2097152 : W).toNat := ⟨by decide, fun x x1 x2 => by
    have := align8_toNat x
    rw [show (271656681472 : W).toNat = 271656681472 from rfl] at x1 x2
    rw [show (2097152 : W).toNat = 2097152 from rfl] at x2
    exact hdom _ (by omega) (by omega) (by omega)⟩
  have b2 : MapB C 271925116928 (4194304 : W).toNat := ⟨by decide, fun x x1 x2 => by
    have := align8_toNat x
    rw [show (271925116928 : W).toNat = 271925116928 from rfl] at x1 x2
    rw [show (4194304 : W).toNat = 4194304 from rfl] at x2
    exact hdom _ (by omega) (by omega) (by omega)⟩
  refine wp_st64 (show C.dom 68719479408 = true from hdom MSHc (by decide) (by decide) (by decide)) (wp_retS (wp_seqS ?_))
  refine wp_call_keep (by exact hh) (MapB.zero C 0) b1 fun f1 hf1 => wp_pure (wp_seqS ?_)
  refine wp_call_keep (by exact hh.same hf1) (MapB.zero C 0) b2 fun f2 hf2 => wp_pure ?_
  have hW0 : MW C p mp ep 46 (upd1 s.mem MSHc 46) I fs := hW.shPut hwf (upd1_self _ _ _) fun q hq => upd1_ne _ _ hq
  refine wp_ev (a := ep) (by exact hW0.epc) (wp_popS (wp_seqS (wp_while (fun xs s2 => ∃ w : W, w.toNat ≤ 4096 ∧ xs = [w, ep, a] ∧ SameF s.ffi s2.ffi ∧ MW C p mp ep 46 s2.mem I fs ∧ ∀ q, ¬ GrowW q → s2.mem q = s.mem q) ?_
    ⟨4096, by decide, rfl, hf1.trans hf2, hW0, fun q hq => upd1_ne _ _ fun c => hq (.inr c)⟩)))
  rintro xs s2 ⟨w0, hj, rfl, hf, hWj, hu⟩
  refine ⟨w0, rfl, fun q => wp_pure ⟨hf, ⟨_, sh46 _, mtA_of (sh46 _)⟩, hWj, hu⟩, fun q => ?_⟩
  have j0 : w0.toNat ≠ 0 := fun c => q (BitVec.eq_of_toNat_eq c)
  obtain ⟨k, hk⟩ : ∃ k, k = (w0 - 1).toNat := ⟨_, rfl⟩
  have hk4 : k < 4096 := by rw [hk, BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega
  have amt : (271656681472 : W) + (w0 - 1) <<< (3 : Nat) = mtA k := by rw [hk]; exact mtA_of (by omega)
  have avc : (271925116928 : W) + (w0 - 1) <<< (4 : Nat) = vcA (2 * k) := by rw [hk]; exact vcA_of (by omega)
  obtain ⟨x, x1, x2⟩ := hWj.dyn.mt k (by omega)
  obtain ⟨x', y1, y2⟩ := hWj.old.mt k (by omega)
  obtain rfl := Option.some.inj (x1.symm.trans y1)
  refine wp_ev (a := x) (by show ld64 C s2.mem (271656681472 + (w0 - 1) <<< (3 : Nat)) = _; rw [amt]; exact x1) (wp_popS (wp_seqS ?_))
  -- the second half, from any state that is as good
  have half : ∀ (s3 : St σ), SameF s.ffi s3.ffi → MW C p mp ep 46 s3.mem I fs → (∀ q, ¬ GrowW q → s3.mem q = s.mem q) →
      wp (PM.ev (fun x_1 : St σ => ld64 C x_1.mem (271925116928 + (w0 - 1) <<< (4 : Nat))) fun v => if (v ^^^ ep) >>> (32 : Nat) = 0 then PM.ev (fun x_1 => ld64 C x_1.mem (271925116928 + (w0 - 1) <<< (4 : Nat) + 8)) fun v_1 => PM.upd (fun x_1 => st64 C x_1 (271925116928 + (w0 - 1) <<< (4 : Nat)) 0)
          (PM.upd (fun x_1 => st64 C x_1 (271925116928 + ((v &&& 4294967295) * 11400714819323198485) >>> (46 : Nat) <<< (4 : Nat)) v)
          (PM.upd (fun x_1 => st64 C x_1 (271925116928 + ((v &&& 4294967295) * 11400714819323198485) >>> (46 : Nat) <<< (4 : Nat) + 8) v_1)
          (PM.pure (SR.norm [v, 271925116928 + ((v &&& 4294967295) * 11400714819323198485) >>> (46 : Nat) <<< (4 : Nat), w0 - 1, ep, a])))) else PM.pure (SR.norm [v, 271925116928 + (w0 - 1) <<< (4 : Nat), w0 - 1, ep, a]))
        (popQ (fun vs => vs.tail.tail) (loopQ (fun xs s2 => ∃ w : W, w.toNat ≤ 4096 ∧ xs = [w, ep, a] ∧ SameF s.ffi s2.ffi ∧ MW C p mp ep 46 s2.mem I fs ∧ ∀ q, ¬ GrowW q → s2.mem q = s.mem q)
          (seqQ (fun x => PM.pure (SR.retv (271656681472 + ((x.getD 2 0 ^^^ x.getD 2 0 >>> (29 : Nat)) * 1609587929392839161) >>> (46 : Nat) <<< (3 : Nat))))
            (retQ fun w s' => SameF s.ffi s'.ffi ∧ (∃ j, j < 2 ^ 18 ∧ w = mtA j) ∧ MW C p mp ep 46 s'.mem I fs ∧ ∀ q, ¬ GrowW q → s'.mem q = s.mem q) X))) X s3 := by
    intro s3 h1 h2 h3
    rw [avc]
    obtain ⟨w, r, w1, w2, w3⟩ := h2.dyn.vc k (by omega)
    obtain ⟨w', z1, z2⟩ := h2.old.vc k (by omega)
    obtain rfl := Option.some.inj (w1.symm.trans z1)
    refine wp_ev (a := w) (by exact w1) (wp_ite (fun qe => ?_) fun _ => wp_pure ⟨w0 - 1, by omega, rfl, h1, h2, h3⟩)
    have hin := ep_test.mp qe
    generalize hh : ((w &&& 4294967295) * 11400714819323198485) >>> (46 : Nat) = hsh
    have hl : hsh.toNat < 2 ^ 18 := by rw [← hh]; exact sh46 _
    rw [vcA_8 (by omega), vcA_of hl, vcA_8 hl]
    refine wp_ev (a := r) (by exact w2) (wp_st64 (dvc (by omega)) (wp_st64 (dvc (by omega)) (wp_st64 (dvc (by omega)) (wp_pure ?_))))
    have ne1 : vcA (2 * k + 1) ≠ vcA (2 * k) := fun e => by have := congrArg BitVec.toNat e; rw [vcA_nat (by omega), vcA_nat (by omega)] at this; omega
    have ne2 : vcA (2 * hsh.toNat) ≠ vcA (2 * hsh.toNat + 1) := fun e => by have := congrArg BitVec.toNat e; rw [vcA_nat (by omega), vcA_nat (by omega)] at this; omega
    have r0 : s3.mem (vcA (2 * k + 1)) = r := by
      unfold ld64 at w2; rw [ite_eq_left (dvc (by omega))] at w2; exact Option.some.inj w2
    have hA : MW C p mp ep 46 (upd1 s3.mem (vcA (2 * k)) 0) I fs := h2.vcPut hwf (j := k) (by omega) (w := 0) (r := r) (by rw [show (0 : W).toNat = 0 from rfl]; omega) (fun e => absurd e h2.zero_ep) (upd1_self _ _ _)
      (by rw [upd1_ne _ _ ne1, r0]) fun q q1 _ => upd1_ne _ _ q1
    refine ⟨w0 - 1, by omega, rfl, h1, hA.vcPut hwf hl z2 (fun _ => w3 hin) (by dsimp only; rw [upd1_ne _ _ ne2]; exact upd1_self _ _ _) (upd1_self _ _ _) fun q q1 q2 => by dsimp only; rw [upd1_ne _ _ q2, upd1_ne _ _ q1], fun q hq => ?_⟩
    show upd1 (upd1 (upd1 _ _ _) _ _) _ _ q = _
    rw [upd1_ne _ _ fun e => hq (by rw [e]; exact .vc (by omega)), upd1_ne _ _ fun e => hq (by rw [e]; exact .vc (by omega)), upd1_ne _ _ fun e => hq (by rw [e]; exact .vc (by omega))]
    exact h3 q hq
  refine wp_ite (fun qe => ?_) fun _ => wp_pure (half s2.dec hf hWj hu)
  have hin := ep_test.mp qe
  obtain ⟨i, e, i1, i2, i3, i4⟩ := x2 hin
  obtain ⟨hob, -, -, hz⟩ := hWj.at i3
  obtain ⟨as, k1, k2, k3⟩ := hob.key i4
  have i1' : i < 2 ^ 29 := i1
  rw [low30 i2 i1, MA8 i1, MA16 i1, MA20 i1]
  have a2 := MA_toNat (i := i) (k := 2) (by omega)
  refine wp_ev (a := s2.mem (MA i 2)) (by show ld64 C s2.mem (MA i 2) = _; unfold ld64; rw [ite_eq_left (hdom _ (by omega) (by omega) (by omega))]) (wp_ev (a := nw as.length) (by exact k1) (wp_popS ?_))
  rw [MA_idx (by omega)]
  generalize s2.mem (MA i 2) = w8
  refine wp_seqS (wp_while (fun ys s3 => ∃ (l : Nat) (g : W), l ≤ as.length ∧ ys = [MA i (5 + as.length), MA i (5 + l), g, MA i 0, x, 271656681472 + (w0 - 1) <<< (3 : Nat), w0 - 1, ep, a] ∧ s3.mem = s2.mem ∧ s3.ffi = s2.ffi) ?_ ⟨0, _, Nat.zero_le _, rfl, rfl, rfl⟩)
  rintro ys s3 ⟨l, g, hl, rfl, e1, e2⟩
  have el : MA i (5 + l) = MA i (5 + as.length) ↔ l = as.length := ⟨fun q => by
    have := congrArg BitVec.toNat q; rw [MA_toNat (by omega), MA_toNat (by omega)] at this; omega, fun q => by rw [q]⟩
  refine ⟨if MA i (5 + l) ≠ MA i (5 + as.length) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · -- the row goes to its place
    generalize hh : ((g ^^^ g >>> (29 : Nat)) * 1609587929392839161) >>> (46 : Nat) = hsh
    show wp (PM.upd (fun x_1 => st64 C x_1 (271656681472 + (w0 - 1) <<< (3 : Nat)) 0) (PM.upd (fun x_1 => st64 C x_1 (271656681472 + ((g ^^^ g >>> (29 : Nat)) * 1609587929392839161) >>> (46 : Nat) <<< (3 : Nat)) x) (PM.pure _))) _ _ _
    rw [hh, amt]
    have hl : hsh.toNat < 2 ^ 18 := by rw [← hh]; exact sh46 _
    rw [mtA_of hl]
    refine wp_st64 (dmt (by omega)) (wp_st64 (dmt hl) (wp_pure ?_))
    have hA : MW C p mp ep 46 (upd1 s3.mem (mtA k) 0) I fs := by
      rw [e1]
      exact hWj.mtPut hwf (j := k) (by omega) (w := 0) (by rw [show (0 : W).toNat = 0 from rfl]; omega) (fun e => absurd e hWj.zero_ep) (upd1_self _ _ _) fun q q1 => upd1_ne _ _ q1
    refine half _ (by show SameF s.ffi s3.ffi; rw [e2]; exact hf) (hA.mtPut hwf hl y2 (fun _ => ⟨i, e, i1, i2, i3, i4⟩) (upd1_self _ _ _) fun q q1 => upd1_ne _ _ q1) fun q hq => ?_
    show upd1 (upd1 _ _ _) _ _ q = _
    rw [upd1_ne _ _ fun e => hq (by rw [e]; exact .mt (by omega)), upd1_ne _ _ fun e => hq (by rw [e]; exact .mt (by omega)), e1]
    exact hu q hq
  · have hl' : l < as.length := by
      have : l ≠ as.length := fun c => q (by rw [ite_eq_right (fun x => x (el.mpr c))])
      omega
    refine wp_ev (a := as[l]) (by show ld32 C s3.mem (MA i (5 + l)) = _; rw [e1]; exact k2 l _ (List.getElem?_eq_getElem hl')) (wp_pure ⟨l + 1, (g ^^^ as[l]) * 14029467366897019727, hl', ?_, e1, e2⟩)
    show [_, MA i (5 + l) + 4, (g ^^^ as[l]) * 14029467366897019727, _, _, _, _, _, _] = _
    rw [show MA i (5 + l) + 4 = MA i (5 + (l + 1)) from MA_add (d := 1) (by omega)]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.grow_wp
