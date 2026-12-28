import ConPanqueque.Lift.Trial.Far
import ConPanqueque.NM.L2.FTrim

/-!
# Trial: the loops that copy the entries of a frame

`lowb`: the lowest set bit.  `selE_step`: one bit of the source mask.  **`wp_copyH`**: all entries are copied and
hashed.  **`wp_sel`**: the entries at the bits of `take` are copied and hashed.
-/

namespace NM.L2

theorem popBelow_pos {x : Nat} (h0 : 0 < x) (hx : x < 2 ^ 64) : 0 < popBelow x 64 := by
  rw [popBelow_lowClr 64 x h0 hx]; omega

/-- The lowest set bit. -/
def lowb (x : Nat) : Nat := x - lowClr x

theorem lowb_odd {x : Nat} (h : x % 2 = 1) : lowb x = 1 := by
  unfold lowb; rw [lowClr_odd h]; omega

theorem lowb_even {x : Nat} (h : x % 2 = 0) (h0 : 0 < x) : lowb x = 2 * lowb (x / 2) := by
  unfold lowb; rw [lowClr_even h h0]; omega

/-- `t` has bits of `s` only. -/
def SubB (t s : Nat) : Prop := t &&& s = t

theorem SubB.half {t s : Nat} (h : SubB t s) : SubB (t / 2) (s / 2) := by
  unfold SubB at h ⊢; rw [← Nat.and_div_two, h]

theorem SubB.even {t s : Nat} (h : SubB t s) (hs : s % 2 = 0) : t % 2 = 0 := by
  unfold SubB at h; rw [and_split, hs] at h; omega

theorem SubB.pos {t s : Nat} (h : SubB t s) (ht : 0 < t) : 0 < s :=
  Nat.pos_of_ne_zero fun e => by unfold SubB at h; rw [e, Nat.and_zero] at h; omega

theorem SubB.mk2 {t s : Nat} (h : SubB (t / 2) (s / 2)) (hb : t % 2 * (s % 2) = t % 2) : SubB t s := by
  unfold SubB at h ⊢; rw [and_split, h, hb]; omega

/-- One set bit of the source mask: it owns the next entry, which is taken if it is the lowest bit of `t`. -/
theorem selE_step : ∀ (w s t e : Nat) (es : List Nat), s < 2 ^ w → SubB t s → 0 < t →
    (lowb s = lowb t → selE w s t (e :: es) = e :: selE w (lowClr s) (lowClr t) es ∧ SubB (lowClr t) (lowClr s)) ∧
    (lowb s ≠ lowb t → selE w s t (e :: es) = selE w (lowClr s) t es ∧ SubB t (lowClr s))
  | 0, s, t, e, es, hs, ht, h0 => by have := ht.pos h0; simp at hs; omega
  | w + 1, s, t, e, es, hs, ht, h0 => by
    have hs0 := ht.pos h0
    rcases Nat.mod_two_eq_zero_or_one s with hse | hso
    · have hte := ht.even hse
      have h02 : 0 < t / 2 := by omega
      obtain ⟨i1, i2⟩ := selE_step w (s / 2) (t / 2) e es (by rw [Nat.pow_succ] at hs; omega) ht.half h02
      have c1 : lowClr s / 2 = lowClr (s / 2) := by rw [lowClr_even hse hs0]; omega
      have c2 : lowClr t / 2 = lowClr (t / 2) := by rw [lowClr_even hte h0]; omega
      have m1 : lowClr s % 2 = 0 := by rw [lowClr_even hse hs0]; omega
      have m2 : lowClr t % 2 = 0 := by rw [lowClr_even hte h0]; omega
      rw [selE_even (by omega), selE_even (w := w) (sm := lowClr s) (tk := lowClr t) (by omega),
        selE_even (w := w) (sm := lowClr s) (tk := t) (by omega), c1, c2, lowb_even hse hs0, lowb_even hte h0]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := i1 (by omega)
        exact ⟨a, SubB.mk2 (by rw [c1, c2]; exact b) (by rw [m2]; omega)⟩
      · obtain ⟨a, b⟩ := i2 (by omega)
        exact ⟨a, SubB.mk2 (by rw [c1]; exact b) (by rw [hte]; omega)⟩
    · have c1 : lowClr s = s - 1 := lowClr_odd hso
      have d1 : (s - 1) / 2 = s / 2 := by omega
      have d2 : (s - 1) % 2 = 0 := by omega
      rw [lowb_odd hso, c1, selE_even (w := w) (sm := s - 1) (tk := lowClr t) (by omega),
        selE_even (w := w) (sm := s - 1) (tk := t) (by omega), d1, selE, ite_eq_left hso]
      rcases Nat.mod_two_eq_zero_or_one t with hte | hto
      · have lt := lowb_even hte h0
        refine ⟨fun h => by omega, fun _ => ⟨by rw [ite_eq_right (by omega)]; rfl, ?_⟩⟩
        exact SubB.mk2 (by rw [d1]; exact ht.half) (by rw [hte]; omega)
      · have c2 : lowClr t = t - 1 := lowClr_odd hto
        have d3 : (t - 1) / 2 = t / 2 := by omega
        rw [lowb_odd hto, c2, d3, ite_eq_left hto]
        exact ⟨fun _ => ⟨rfl, SubB.mk2 (by rw [d1, d3]; exact ht.half) (by rw [d2]; omega)⟩, fun h => absurd rfl h⟩

theorem selE_none : ∀ (w s : Nat) (es : List Nat), selE w s 0 es = []
  | 0, _, _ => rfl
  | w + 1, s, [] => rfl
  | w + 1, s, e :: es => by
    rw [selE, Nat.zero_div, selE_none w _ es, selE_none w _ (e :: es)]; simp

end NM.L2

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat b2w)
open ConPanqueque.Lift.Vals (hstep)
open NM.L2 (lowClr lowb selE selE_step SubB popBelow popBelow_lowClr popBelow_pos lowClr_le selE_none)

variable {σ : Type}

theorem neg_toNat {x : W} (h : 0 < x.toNat) : (0 - x).toNat = 2 ^ 64 - x.toNat := by
  have h0 : (0 : W).toNat = 0 := rfl
  have := x.isLt
  rw [BitVec.toNat_sub, h0]; omega

theorem pred_toNat {x : W} (h : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  have h1 : (1 : W).toNat = 1 := rfl
  have := x.isLt
  rw [BitVec.toNat_sub, h1]; omega

/-- `x & -x` is the lowest set bit, and `x ^ (x & -x)` clears it. -/
theorem lowb_w {x : W} (h : 0 < x.toNat) :
    (x ^^^ x &&& 0 - x).toNat = lowClr x.toNat ∧ (x &&& 0 - x).toNat = lowb x.toNat := by
  have hn : 0 - x = ~~~(x - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [neg_toNat h, BitVec.toNat_not, pred_toNat h]; have := x.isLt; omega
  have e1 : x ^^^ (x &&& ~~~(x - 1)) = x &&& (x - 1) := by
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases x[i] <;> cases (x - 1)[i] <;> rfl
  have e2 : (x &&& x - 1).toNat = lowClr x.toNat := by
    rw [BitVec.toNat_and, pred_toNat h]; rfl
  have e3 : (x &&& ~~~(x - 1)) = x - (x &&& (x - 1)) := by
    have hs : x &&& ~~~(x - 1) = x ^^^ (x &&& (x - 1)) := by
      ext i hi
      simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
      cases x[i] <;> cases (x - 1)[i] <;> rfl
    have ha : (x &&& ~~~(x - 1)) + (x &&& (x - 1)) = x := by
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · ext i hi
        simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
        cases x[i] <;> cases (x - 1)[i] <;> rfl
      · ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
        cases x[i] <;> cases (x - 1)[i] <;> rfl
    rw [← BitVec.eq_sub_iff_add_eq] at ha
    exact ha
  rw [hn]
  refine ⟨by rw [e1, e2], ?_⟩
  have hle := lowClr_le x.toNat
  have := x.isLt
  rw [e3, BitVec.toNat_sub, e2]; unfold lowb; omega

/-- The list at `d` grows by one word. -/
theorem snoc_at {C : Ctx} {m : W → W} {d x : W} {out : List W} (h : ArgsAt C m d out) (hx : lo32 x = x)
    (hf : d.toNat + 4 * (out.length + 1) < 2 ^ 64) (hd : C.dom (align8 (slot4 d out.length)) = true) :
    ∃ m', st32 C m (slot4 d out.length) x = some m' ∧ ArgsAt C m' d (out ++ [x]) ∧
      ∀ a : W, (a.toNat < d.toNat - d.toNat % 8 ∨ d.toNat + 4 * (out.length + 1) ≤ a.toNat) → m' a = m a := by
  have r := h.toNat (Nat.le_refl _); have al := h.al
  have q := align8_toNat (slot4 d out.length)
  obtain ⟨m', e, w, g, k⟩ := st32_frame (C := C) (m := m) x (a := slot4 d out.length) (by omega) hd
  refine ⟨m', e, ?_, fun a ha => k a (ne_of_toNat (by omega))⟩
  refine (h.congr fun a a1 a2 a3 => g a a1 (ne_of_toNat (by omega))).append ⟨by omega, by simp only [List.length_singleton]; omega, fun j y hy => ?_⟩
  have hj : j = 0 := by
    have := (List.getElem?_eq_some_iff.mp hy).1; simp only [List.length_singleton] at this; omega
  subst hj
  obtain rfl : x = y := by simpa using hy
  rw [slot4_zero, w, hx]

/-- What a copy into the free area at `d` leaves: the words copied, the rest of the memory. -/
structure Copied (C : Ctx) (m0 m : W → W) (d : W) (N : Nat) (out : List W) : Prop where
  at_ : ArgsAt C m d out
  same : ∀ a : W, (a.toNat < d.toNat - d.toNat % 8 ∨ d.toNat + 4 * N ≤ a.toNat) → m a = m0 a

/-- **The copy of all entries**, hashed on the way. -/
theorem wp_copyH {C : Ctx} {s : St σ} {m0 : W → W} {p d h0 : W} {out l : List W} {N : Nat}
    (hc : Copied C m0 s.mem d N out) (hl : ArgsAt C m0 p l) (hlo : ∀ x ∈ l, lo32 x = x)
    (hN : out.length + l.length ≤ N) (df : d.toNat + 4 * N < 2 ^ 64)
    (hd : ∀ j, j < N → C.dom (align8 (slot4 d j)) = true) (hap : p.toNat + 4 * l.length ≤ d.toNat - d.toNat % 8)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → W → List W)
    (hcd : ∀ q e h s, cond (loc q e h) s = some (if q < slot4 p l.length then 1 else 0))
    (hb : ∀ q e h, body (loc q e h) = PM.ev (fun s => ld32 C s.mem q) fun v =>
      PM.upd (fun m => st32 C m e v) (PM.pure (.norm (loc (q + 4) (e + 4) (hstep h v)))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ m' c, Copied C m0 m' d N (out ++ l) → Q (.norm (loc (slot4 p l.length)
      (slot4 d (out ++ l).length) ((out ++ l).foldl hstep h0))) ⟨m', c, s.ffi⟩) :
    wp (PM.while cond body (loc p (slot4 d out.length) (out.foldl hstep h0))) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧ vs = loc (slot4 p j) (slot4 d (out ++ l.take j).length)
      ((out ++ l.take j).foldl hstep h0) ∧ s'.ffi = s.ffi ∧ Copied C m0 s'.mem d N (out ++ l.take j)) ?_
    ⟨0, Nat.zero_le _, by rw [slot4_zero, List.take_zero, List.append_nil], rfl, by
      rw [List.take_zero, List.append_nil]; exact hc⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hf, hcj⟩
  obtain rfl : f = s.ffi := hf
  have hcj : Copied C m0 m d N (out ++ l.take j) := hcj
  have q1 := hl.toNat hj; have q2 := hl.toNat (Nat.le_refl _); have q3 := hl.al
  refine ⟨_, hcd _ _ _ _, fun e => ?_, fun e => ?_⟩
  · have e := b2w.mp e
    rw [BitVec.lt_def, q1, q2] at e
    obtain rfl : j = l.length := by omega
    rw [List.take_length] at hcj ⊢; exact hQ m c hcj
  · have e : slot4 p j < slot4 p l.length := Decidable.byContradiction fun hn => e (b2w.mpr hn)
    rw [BitVec.lt_def, q1, q2] at e
    have hjl : j < l.length := by omega
    have hg : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    have hlen : (out ++ l.take j).length = out.length + j := by rw [List.length_append, List.length_take]; omega
    have hsn : out ++ l.take (j + 1) = (out ++ l.take j) ++ [l[j]] := by
      rw [List.take_add_one, hg, List.append_assoc]; rfl
    have q := align8_toNat (slot4 p j)
    rw [hb]
    refine wp_ev (a := l[j]) ((ld32_congr (by omega) (hcj.same _ (.inl (by omega)))).trans (hl.rd j _ hg)) ?_
    obtain ⟨m2, e2, w2, k2⟩ := snoc_at hcj.at_ (hlo _ (List.getElem_mem hjl)) (by omega) (hd _ (by omega))
    refine wp_upd (m := m2) e2 (wp_pure ⟨j + 1, hjl, ?_, rfl, ?_⟩)
    · have hl2 : ((out ++ l.take j) ++ [l[j]]).length = (out ++ l.take j).length + 1 := by
        rw [List.length_append]; rfl
      have hf2 : ((out ++ l.take j) ++ [l[j]]).foldl hstep h0 = hstep ((out ++ l.take j).foldl hstep h0) l[j] := by
        rw [List.foldl_append]; rfl
      rw [hsn, hl2, hf2, slot4_succ, slot4_succ]
    · rw [hsn]; exact ⟨w2, fun a ha => (k2 a (by omega)).trans (hcj.same a ha)⟩

/-- **The copy of the entries at the bits of `take`.** -/
theorem wp_sel {C : Ctx} {s : St σ} {m0 : W → W} {p d h0 tk sm : W} {out : List W} {es : List Nat} {V : Nat → W} {N : Nat}
    (hc : Copied C m0 s.mem d N out) (hl : ArgsAt C m0 p (es.map V)) (hlo : ∀ x ∈ es, lo32 (V x) = V x)
    (hN : out.length + (selE 64 sm.toNat tk.toNat es).length ≤ N) (df : d.toNat + 4 * N < 2 ^ 64)
    (hsub : SubB tk.toNat sm.toNat) (hcnt : es.length = popBelow sm.toNat 64)
    (hd : ∀ j, j < N → C.dom (align8 (slot4 d j)) = true) (hap : p.toNat + 4 * es.length ≤ d.toNat - d.toNat % 8)
    {cond c1 : List W → St σ → Option W} {body ib : List W → PM σ SR} {k k2 : List W → PM σ SR}
    (loc : W → W → W → W → W → List W)
    (hcd : ∀ q e h t u s, cond (loc q e h t u) s = some t)
    (hb : ∀ q e h t u, body (loc q e h t u) = PM.popS List.tail (PM.seqS (PM.while c1 ib
      ((t &&& 0 - t) :: loc q e h (t ^^^ t &&& 0 - t) u)) k))
    (hc1 : ∀ vs s, c1 vs s = some 1)
    (hib : ∀ b q e h t u, ib (b :: loc q e h t u) = PM.popS List.tail (PM.seqS (if u &&& 0 - u = b then
        PM.pure (.brk ((u &&& 0 - u) :: b :: loc q e h t (u ^^^ u &&& 0 - u)))
      else PM.pure (.norm ((u &&& 0 - u) :: b :: loc q e h t (u ^^^ u &&& 0 - u)))) k2))
    (hk2 : ∀ y b q e h t u, k2 (y :: b :: loc q e h t u) = PM.pure (.norm (y :: b :: loc (q + 4) e h t u)))
    (hk : ∀ b q e h t u, k (b :: loc q e h t u) = PM.ev (fun s => ld32 C s.mem q) fun v =>
      PM.upd (fun m => st32 C m e v) (PM.pure (.norm (b :: loc (q + 4) (e + 4) (hstep h v) t u))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ m' c q u, Copied C m0 m' d N (out ++ (selE 64 sm.toNat tk.toNat es).map V) → Q (.norm (loc q
      (slot4 d (out ++ (selE 64 sm.toNat tk.toNat es).map V).length)
      ((out ++ (selE 64 sm.toNat tk.toNat es).map V).foldl hstep h0) 0 u)) ⟨m', c, s.ffi⟩) :
    wp (PM.while cond body (loc p (slot4 d out.length) (out.foldl hstep h0) tk sm)) Q X s := by
  generalize hT : (selE 64 sm.toNat tk.toNat es).map V = T at hQ
  have hTl : (selE 64 sm.toNat tk.toNat es).length = T.length := by rw [← hT, List.length_map]
  rw [hTl] at hN
  have rdE : ∀ {m : W → W} {o : List W} {j : Nat} (hjl : j < es.length), Copied C m0 m d N o →
      ld32 C m (slot4 p j) = some (V es[j]) := fun {m o j} hjl hcm => by
    have hlen : (es.map V).length = es.length := List.length_map _
    have q1 := hl.toNat (j := j) (by omega); have q3 := hl.al
    have q := align8_toNat (slot4 p j)
    exact (ld32_congr (by omega) (hcm.same _ (.inl (by omega)))).trans
      (hl.rd j _ (by rw [List.getElem?_map, List.getElem?_eq_getElem hjl]; rfl))
  refine wp_while (fun vs s' => ∃ (j : Nat) (o : List W) (t u : W), vs = loc (slot4 p j) (slot4 d o.length)
      (o.foldl hstep h0) t u ∧ s'.ffi = s.ffi ∧ Copied C m0 s'.mem d N o ∧ SubB t.toNat u.toNat ∧ j ≤ es.length ∧
      (es.drop j).length = popBelow u.toNat 64 ∧ o ++ (selE 64 u.toNat t.toNat (es.drop j)).map V = out ++ T) ?_
    ⟨0, out, tk, sm, by rw [slot4_zero], rfl, hc, hsub, Nat.zero_le _, hcnt, by rw [List.drop_zero, hT]⟩
  rintro vs ⟨m, c, f⟩ ⟨j, o, t, u, rfl, hf, hcm, hs, hj, hpc, htot⟩
  obtain rfl : f = s.ffi := hf
  have hcm : Copied C m0 m d N o := hcm
  refine ⟨t, hcd _ _ _ _ _ _, fun e => ?_, fun ht => ?_⟩
  · subst e
    have z : (0 : W).toNat = 0 := rfl
    rw [z, selE_none, List.map_nil, List.append_nil] at htot
    subst htot; exact hQ m c _ _ hcm
  have ht0 : 0 < t.toNat := Nat.pos_of_ne_zero fun e => ht (BitVec.eq_of_toNat_eq e)
  obtain ⟨t1, t2⟩ := lowb_w ht0
  rw [hb]
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ (j : Nat) (u : W), vs = (t &&& 0 - t) :: loc (slot4 p j)
      (slot4 d o.length) (o.foldl hstep h0) (t ^^^ t &&& 0 - t) u ∧ s'.mem = m ∧ s'.ffi = s.ffi ∧
      SubB t.toNat u.toNat ∧ j ≤ es.length ∧ (es.drop j).length = popBelow u.toNat 64 ∧
      o ++ (selE 64 u.toNat t.toNat (es.drop j)).map V = out ++ T) ?_ ⟨j, u, rfl, rfl, rfl, hs, hj, hpc, htot⟩))
  clear hs hj hpc htot
  rintro vs ⟨m', c', f⟩ ⟨j, u, rfl, hm, hf, hs, hj, hpc, htot⟩
  obtain rfl : m' = m := hm
  obtain rfl : f = s.ffi := hf
  refine ⟨1, hc1 _ _, fun e => absurd e (by decide), fun _ => ?_⟩
  have hu0 := hs.pos ht0
  obtain ⟨u1, u2⟩ := lowb_w hu0
  have hpp := popBelow_pos hu0 u.isLt
  have hcl := popBelow_lowClr 64 u.toNat hu0 u.isLt
  have hjl : j < es.length := by rw [List.length_drop] at hpc; omega
  have hdr : es.drop j = es[j] :: es.drop (j + 1) := List.drop_eq_getElem_cons hjl
  obtain ⟨st1, st2⟩ := selE_step 64 u.toNat t.toNat es[j] (es.drop (j + 1)) u.isLt hs ht0
  have hpc' : (es.drop (j + 1)).length = popBelow (lowClr u.toNat) 64 := by
    rw [List.length_drop] at hpc ⊢; omega
  rw [hdr] at htot
  rw [hib]
  refine wp_popS (wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => ?_))
  · -- the bit of `take`: its entry is copied
    obtain ⟨e1, e2⟩ := st1 (by rw [← t2, ← u2, e])
    rw [e1, List.map_cons] at htot
    show wp (k ((t &&& 0 - t) :: loc _ _ _ _ _)) _ _ _
    rw [hk]
    refine wp_ev (a := V es[j]) (rdE hjl hcm) ?_
    have hol : o.length + 1 ≤ N := by
      have := congrArg List.length htot
      simp only [List.length_append, List.length_cons] at this; omega
    obtain ⟨m2, e3, w2, k3⟩ := snoc_at hcm.at_ (hlo _ (List.getElem_mem hjl)) (by omega) (hd _ (by omega))
    refine wp_upd (m := m2) e3 (wp_pure ⟨j + 1, o ++ [V es[j]], t ^^^ t &&& 0 - t, u ^^^ u &&& 0 - u, ?_, rfl,
      ⟨w2, fun a ha => (k3 a (by omega)).trans (hcm.same a ha)⟩, by rw [t1, u1]; exact e2, hjl, by rw [u1]; exact hpc', ?_⟩)
    · rw [List.foldl_append, List.length_append, List.length_singleton, slot4_succ, slot4_succ]; rfl
    · rw [t1, u1, List.append_assoc]; exact htot
  · obtain ⟨e1, e2⟩ := st2 fun h => e (BitVec.eq_of_toNat_eq (by rw [u2, t2, h]))
    rw [e1] at htot
    refine wp_pure ?_
    show wp (k2 (_ :: (t &&& 0 - t) :: loc _ _ _ _ _)) _ _ _
    rw [hk2]
    exact wp_pure ⟨j + 1, u ^^^ u &&& 0 - u, by rw [slot4_succ]; rfl, rfl, rfl, by rw [u1]; exact e2, hjl,
      by rw [u1]; exact hpc', by rw [u1]; exact htot⟩

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.wp_copyH
#print axioms ConPanqueque.Lift.Stores.wp_sel
