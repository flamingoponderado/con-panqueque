import ConPanqueque.Lift.Trial.SubTab

/-!
# Trial: a frame from its words

**`fr_intern_wp`**: `fr_intern(inst, fm, far, buf, k)`, where the words are the packed form of a frame and `buf` holds its entries, is `internF`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FW FCell FRep FarOK farL internF)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

theorem four_ofNat (p : W) (j : Nat) : p + BitVec.ofNat 64 (4 * j) = slot4 p j := by
  unfold slot4; congr 1

theorem fr_intern_wp {s : St σ} (hG : Region.Dom C) (hX : ∀ w s, X (nm [69, 114, 114]) w s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hc : FrcOK C s.mem I fs) (hh : DropOk s.ffi relName)
    {w : FW} {fr : FRec} (hw : FRep cells w fr) (hfr : FrOK fs.vals.size fr) {bf : W} (hb : ArgsAt C s.mem bf (w.ents.map I.V)) (hbo : 2 ^ 34 + 2 ^ 31 + 8 ≤ bf.toNat)
    (hwl : w.ents.length ≤ 63) (hwv : ∀ x ∈ w.ents, x ≠ 0 ∧ x < fs.vals.size) :
    wp (Nm.l_fr_intern C (nw w.inst) (BitVec.ofNat 64 w.mask) (nw w.far) bf (BitVec.ofNat 64 w.ents.length)) (FrGot C s I S nn fs ty (internF fr fs)) X s := by
  have hD := h.st.fra.dom
  have n1 := h.st.fra.n1
  have n0 := chain_le h.st.fra.chain
  have f0 : F0.toNat = 2147483648 := rfl
  have hFn : (BitVec.ofNat 64 F.n).toNat = F.n := by rw [BitVec.toNat_ofNat]; omega
  have r8 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by rw [rowF_toNat (by omega), hFn]
  have hd36 : (rowF (BitVec.ofNat 64 F.n) + 36).toNat = 8 * F.n + 36 := by rw [← r8]; exact addK _ 36 (by omega)
  have hlen : (w.ents.map I.V).length = w.ents.length := List.length_map _
  have hbf := hb.fits; have hba := hb.al
  rw [hlen] at hbf
  unfold Nm.l_fr_intern
  show wp (Nm.s_fr_intern C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_intern]
  refine wp_ev (a := BitVec.ofNat 64 F.n) (by show ld64 C _ FWP = _; rw [ld64, ite_eq_left hD.fw, h.st.fra.nxt]) (wp_retS (wp_seqS ?_))
  generalize hde : rowF (BitVec.ofNat 64 F.n) + 36 = d at hd36
  have hde' : BitVec.ofNat 64 F.n <<< (3 : Nat) + 36 = d := hde
  have hdd : ∀ j, j < 64 → C.dom (align8 (slot4 d j)) = true := fun j hj => by
    have q := align8_toNat (slot4 d j)
    have q2 : (slot4 d j).toNat = d.toNat + 4 * j := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact hD.reg _ (by omega) (by omega) (by omega)
  let H0 : W := (BitVec.ofNat 64 w.mask ^^^ nw w.inst <<< (32 : Nat) ^^^ nw w.far) * 11400714819323198485
  let R : List W := [nw w.inst, BitVec.ofNat 64 w.mask, nw w.far, bf, BitVec.ofNat 64 w.ents.length]
  have ee : BitVec.ofNat 64 w.ents.length <<< (2 : Nat) = BitVec.ofNat 64 (4 * w.ents.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hlo : ∀ x ∈ w.ents.map I.V, lo32 x = x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact lo32_small (h.V_lt (Nat.pos_of_ne_zero (hwv y hy).1) (hwv y hy).2)
  refine wp_while (fun vs s' => ∃ j, j ≤ w.ents.length ∧
      vs = BitVec.ofNat 64 (4 * w.ents.length) :: BitVec.ofNat 64 (4 * j) :: d :: ((w.ents.map I.V).take j).foldl hstep H0 :: R ∧ s'.ffi = s.ffi ∧
      Copied C s.mem s'.mem d 64 ((w.ents.map I.V).take j)) ?_ ⟨0, Nat.zero_le _, ?_, rfl, ⟨⟨by omega, by show _ + 4 * 0 < _; omega, fun j x hx => by simp at hx⟩, fun _ _ => rfl⟩⟩
  · rintro vs ⟨m, ck, f⟩ ⟨j, hj, rfl, hf, hcm⟩
    obtain rfl : f = s.ffi := hf
    have hcm : Copied C s.mem m d 64 ((w.ents.map I.V).take j) := hcm
    have ej : (BitVec.ofNat 64 (4 * j)).toNat = 4 * j := by rw [BitVec.toNat_ofNat]; omega
    have el : (BitVec.ofNat 64 (4 * w.ents.length)).toNat = 4 * w.ents.length := by rw [BitVec.toNat_ofNat]; omega
    have clt : (BitVec.ofNat 64 (4 * j) < BitVec.ofNat 64 (4 * w.ents.length)) ↔ j < w.ents.length := by rw [BitVec.lt_def, ej, el]; omega
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have : ¬ j < w.ents.length := fun d => by
        have c : (if BitVec.ofNat 64 (4 * j) < BitVec.ofNat 64 (4 * w.ents.length) then (1 : W) else 0) = 0 := c
        rw [ite_eq_left (clt.mpr d)] at c; exact absurd c (by decide)
      obtain rfl : j = w.ents.length := by omega
      rw [List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)] at hcm ⊢
      have hM' : Mach C m I S F cells nn fs ty := h.scratch fun a ha => hcm.same a (by omega)
      have hfd : ∃ fd, nw w.far ≠ 0 → ld32 C m (142807662592 + nw w.far <<< (5 : Nat) + 16) = some fd := by
        by_cases h0 : w.far = 0
        · exact ⟨0, fun hn => absurd (by rw [h0]; rfl) hn⟩
        · obtain ⟨x, hx⟩ := NM.L2.get_of_lt (show w.far < cells.size from hw.2.2.2.1)
          have hlt := (Array.getElem?_eq_some_iff.mp hx).1
          have hsz := hfar.sz
          obtain ⟨vd, hvd⟩ := (hfar.row w.far x (Nat.pos_of_ne_zero h0) hx).vd
          have q0 := rowC_toNat (c := w.far) (by omega)
          have q16 : (rowC w.far + 16).toNat = 142807662592 + 32 * w.far + 16 := by rw [← q0]; exact addK _ 16 (by omega)
          have q8 := align8_toNat (rowC w.far + 16)
          have e1 : ld32 C m (rowC w.far + 16) = ld32 C s.mem (rowC w.far + 16) := ld32_congr (by omega) (hcm.same _ (.inr (by omega)))
          exact ⟨vd, fun _ => e1.trans hvd⟩
      obtain ⟨fd, hfd⟩ := hfd
      have key := fr_commit_mach (s := St.dec ⟨m, ck, s.ffi⟩) (g := fun a => (ld32 C m (rowV a + 12)).getD 0) (fun s => hX _ s) hM' hw hfr
        (by rw [hde]; exact hcm.at_) hfd (fun x hx => hM'.vdw (hwv x hx).1 (hwv x hx).2) hh.hint
      show wp (PM.call (Nm.l_fr_commit C (BitVec.ofNat 64 w.ents.length) (nw w.inst) (BitVec.ofNat 64 w.mask) (nw w.far) ((w.ents.map I.V).foldl hstep H0)) _ _) _ _ _
      refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
      rintro x s' ⟨e1, f1, fs', I', F', e2, e3, e4, e5, e6, e7⟩
      exact wp_pure (FrGot.of_S hG hfar hT hc e1 e2 (internF_grow e2).1 e3 e4 e5 e6 fun a ha => (e7 a ha).trans (hcm.same a (by
        have : ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) := fun q => ha (.inr (.inl (.inl q)))
        omega)))
    · have hj' : j < w.ents.length := Decidable.byContradiction fun d => c (ite_eq_right fun q => d (clt.mp q))
      have hx : (w.ents.map I.V)[j]? = some ((w.ents.map I.V)[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
      generalize (w.ents.map I.V)[j]'(by omega) = x at hx
      have ht : (w.ents.map I.V).take (j + 1) = (w.ents.map I.V).take j ++ [x] := by rw [List.take_add_one, hx]; rfl
      have hol : ((w.ents.map I.V).take j).length = j := by rw [List.length_take]; omega
      have r1 := hb.toNat (j := j) (by omega)
      have q8 := align8_toNat (slot4 bf j)
      have hrd : ld32 C m (slot4 bf j) = some x := (ld32_congr (by omega) (hcm.same _ (.inr (by omega)))).trans (hb.rd j x hx)
      obtain ⟨m2, g1, g2, g3⟩ := snoc_at hcm.at_ (hlo x (List.mem_of_getElem? hx)) (by omega) (hdd _ (by omega))
      rw [hol] at g1 g3
      refine wp_ev (a := x) (by show ld32 C m (bf + BitVec.ofNat 64 (4 * j)) = _; rw [four_ofNat]; exact hrd)
        (wp_upd (m := m2) (by show st32 C m (d + BitVec.ofNat 64 (4 * j)) x = _; rw [four_ofNat]; exact g1) (wp_pure ⟨j + 1, hj', ?_, rfl, ?_⟩))
      · have e4 : BitVec.ofNat 64 (4 * j) + 4 = BitVec.ofNat 64 (4 * (j + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, ej, BitVec.toNat_ofNat, show (4 : W).toNat = 4 from rfl]; omega
        rw [← e4, ht, List.foldl_append]; rfl
      · rw [ht]; exact ⟨g2, fun a ha => (g3 a (by omega)).trans (hcm.same a ha)⟩
  · rw [ee, hde']; rfl
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.fr_intern_wp
