import ConPanqueque.Lift.Trial.NfMem

/-!
# Trial: `nf_add`

**`nf_add_wp`**: `nf_add` is `add`; nothing changes below the normal form or behind the pool.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat slot4_shift slot4_inj addK align8_toNat ne_of_toNat lo32_small ld32_congr)
open ConPanqueque.Lift.Stores (snoc_at wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

scoped notation "POOL" => (149786984448 : Nat)
scoped notation "PEND" => (150322806784 : Nat)

/-- The place of a normal form in the pool. -/
structure Pl (C : Ctx) (nf : W) : Prop where
  al : nf.toNat % 8 = 0
  lo : POOL ≤ nf.toNat
  dom : ∀ a : W, a.toNat % 8 = 0 → POOL ≤ a.toNat → a.toNat < PEND → C.dom a = true

/-- The words outside `[nf, PEND)` are as they were. -/
def Fr (nf : W) (m m' : W → W) : Prop := ∀ a : W, (a.toNat < nf.toNat ∨ PEND ≤ a.toNat) → m' a = m a

theorem Fr.refl (nf : W) (m : W → W) : Fr nf m m := fun _ _ => rfl
theorem Fr.trans {nf : W} {m m1 m2 : W → W} (h : Fr nf m m1) (h' : Fr nf m1 m2) : Fr nf m m2 := fun a ha => (h' a ha).trans (h a ha)

/-- A list below the normal form is as it was. -/
theorem Fr.args {C : Ctx} {nf : W} {m m' : W → W} (h : Fr nf m m') (hal : nf.toNat % 8 = 0) {p : W} {l : List W} (hp : ArgsAt C m p l)
    (hb : p.toNat + 4 * l.length ≤ nf.toNat) : ArgsAt C m' p l :=
  hp.congr fun a a1 a2 a3 => ld32_congr a1 (h _ (by have := align8_toNat a; omega))

/-- The normal form `l` at `nf`. -/
structure NfAt (C : Ctx) (m : W → W) (nf : W) (l : List Tm) : Prop where
  len : ld32 C m nf = some (nw (4 * (enc l).length))
  at_ : ArgsAt C m (nf + 4) (enc l)
  fit : nf.toNat + 4 + 4 * (enc l).length ≤ PEND

theorem srt_len {N : Nat} : ∀ {l : List Nat} {b : Nat}, Srt l → (∀ z ∈ l, b ≤ z ∧ z < N) → l.length ≤ N - b
  | [], _, _, _ => Nat.zero_le _
  | x :: l, b, h, hb => by
    have h' := List.pairwise_cons.mp h
    have := srt_len (b := x + 1) h'.2 fun z hz => ⟨h'.1 z hz, (hb z (List.mem_cons_of_mem _ hz)).2⟩
    have := hb x List.mem_cons_self
    simp only [List.length_cons]; omega

theorem or01 {p q : Prop} [Decidable p] [Decidable q] : ((if p then (1 : W) else 0) ||| if q then 1 else 0) = 0 ↔ ¬ (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide

theorem p4 {nf : W} (h : nf.toNat < 2 ^ 63) : (nf + 4).toNat = nf.toNat + 4 := addK nf 4 (by omega)

theorem glen {l1 l2 : List Tm} {t : Tm} : (enc (l1 ++ t :: l2)).length = (enc l1).length + 3 + t.g.length + (enc l2).length := by
  rw [enc_append, enc_cons, List.length_append, List.length_append, tmW_len]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

/-- One word written behind the list. -/
theorem snoc2 {m : W → W} {nf v : W} {out : List W} (hP : Pl C nf) (h : ArgsAt C m (nf + 4) out) (hv : lo32 v = v) (hf : nf.toNat + 4 + 4 * (out.length + 1) ≤ PEND) :
    ∃ m', st32 C m (slot4 (nf + 4) out.length) v = some m' ∧ ArgsAt C m' (nf + 4) (out ++ [v]) ∧ ld32 C m' nf = ld32 C m nf ∧ Fr nf m m' := by
  have e4 := p4 (nf := nf) (by omega)
  have r := h.toNat (Nat.le_refl _); have al := hP.al; have lo := hP.lo
  have q := align8_toNat (slot4 (nf + 4) out.length)
  have hd : C.dom (align8 (slot4 (nf + 4) out.length)) = true := hP.dom _ (by omega) (by omega) (by omega)
  obtain ⟨m', g1, g2, g3⟩ := snoc_at h hv (by omega) hd
  obtain ⟨m3, e1, -, e2, -⟩ := st32_frame (C := C) (m := m) v (a := slot4 (nf + 4) out.length) (by omega) hd
  obtain rfl : m' = m3 := Option.some.inj (g1.symm.trans e1)
  exact ⟨m', g1, g2, e2 nf (by omega) (ne_of_toNat (by omega)), fun a ha => g3 a (by omega)⟩

/-- The state of the scan: `done` is behind, `rest` ahead. -/
structure SI (C : Ctx) (nf : W) (l : List Tm) (n : Tm) (B : Nat) (s s' : St σ) (done rest : List Tm) : Prop where
  fst : (scan n l).1 = done ++ (scan n rest).1
  snd : (scan n l).2 = (scan n rest).2
  len : (enc (done ++ rest)).length = (enc l).length
  ok : ∀ t ∈ done ++ rest, Ok B t
  at_ : ArgsAt C s'.mem (nf + 4) (enc (done ++ rest))
  hd : ld32 C s'.mem nf = some (nw (4 * (enc l).length))
  fr : Fr nf s.mem s'.mem
  ffi : s'.ffi = s.ffi

/-- The term is kept and the scan goes on. -/
theorem SI.skip {C : Ctx} {nf : W} {l : List Tm} {n : Tm} {B : Nat} {s s' s2 : St σ} {done rest : List Tm} {t : Tm} (h : SI C nf l n B s s' done (t :: rest))
    (hs : scan n (t :: rest) = (t :: (scan n rest).1, (scan n rest).2)) (hm : s2.mem = s'.mem) (hf : s2.ffi = s'.ffi) : SI C nf l n B s s2 (done ++ [t]) rest := by
  have e : done ++ [t] ++ rest = done ++ t :: rest := by simp
  refine ⟨by rw [h.fst, hs]; simp, by rw [h.snd, hs], by rw [e]; exact h.len, by rw [e]; exact h.ok, by rw [e, hm]; exact h.at_, by rw [hm]; exact h.hd,
    by rw [hm]; exact h.fr, hf.trans h.ffi⟩

/-- The new term covers this one, which is marked. -/
theorem SI.drop {C : Ctx} {nf : W} {l : List Tm} {n : Tm} {B : Nat} {s s' : St σ} {done rest : List Tm} {t : Tm} (h : SI C nf l n B s s' done (t :: rest))
    (hP : Pl C nf) (hfit : nf.toNat + 4 + 4 * (enc l).length ≤ PEND)
    (hs : scan n (t :: rest) = (⟨D, t.k, t.g⟩ :: (scan n rest).1, (scan n rest).2)) :
    ∃ m', st32 C s'.mem (slot4 (nf + 4) (enc done).length) 4294967295 = some m' ∧
      ∀ s2 : St σ, s2.mem = m' → s2.ffi = s'.ffi → SI C nf l n B s s2 (done ++ [⟨D, t.k, t.g⟩]) rest := by
  have e4 := p4 (nf := nf) (by omega)
  have al := hP.al; have lo := hP.lo
  have hl := h.len; rw [glen] at hl
  have e1 : enc (done ++ t :: rest) = enc done ++ nw t.a :: (nw t.k :: nw t.g.length :: t.g.map nw ++ enc rest) := by rw [enc_append]; rfl
  have e2 : enc (done ++ [⟨D, t.k, t.g⟩] ++ rest) = enc done ++ nw D :: (nw t.k :: nw t.g.length :: t.g.map nw ++ enc rest) := by
    rw [enc_append, enc_append]; simp [enc, tmW]
  have ha := h.at_; rw [e1] at ha
  have r := ha.toNat (j := (enc done).length) (by simp)
  have q := align8_toNat (slot4 (nf + 4) (enc done).length)
  obtain ⟨m', g1, g2, g3, g4⟩ := set_at (v := nw D) ha (by decide) (hP.dom _ (by omega) (by omega) (by omega))
  refine ⟨m', g1, ?_⟩
  rintro s2 rfl hf
  refine ⟨by rw [h.fst, hs]; simp, by rw [h.snd, hs], ?_, ?_, by rw [e2]; exact g2, by rw [g3 nf (by omega) (ne_of_toNat (by omega))]; exact h.hd,
    h.fr.trans fun a ha => g4 a (ne_of_toNat (by omega)), hf.trans h.ffi⟩
  · rw [← h.len, e1, e2]; simp
  · intro x hx
    have ht := h.ok t (by simp)
    simp only [List.append_assoc, List.mem_append, List.singleton_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact h.ok x (by simp [hx])
    · exact ⟨ht.srt, ht.g, Or.inl rfl, ht.k, Or.inl (show (4294967295 : Nat) ≠ 0 by decide)⟩
    · exact h.ok x (by simp [hx])

/-- The address behind a term. -/
theorem next_at {nf : W} {done : List Tm} {t : Tm} (hg : t.g.length < 2 ^ 32) :
    slot4 (nf + 4) (enc done).length + 12 + nw t.g.length <<< (2 : Nat) = slot4 (nf + 4) (enc (done ++ [t])).length := by
  rw [slot4_12, slot4_add, slot4_shift, nw_toNat hg, slot4_add]
  congr 1
  rw [enc_append, List.length_append, show enc [t] = tmW t from List.append_nil _, tmW_len]; omega

set_option maxHeartbeats 1000000 in
/-- **`nf_add`** is `add`. -/
theorem nf_add_wp (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {nf g : W} {l : List Tm} {n : Tm} {B : Nat} (hP : Pl C nf) (h : NfAt C s.mem nf l) (hl : ∀ t ∈ l, Ok B t)
    (hB : B < 2 ^ 32) (hn : New B n) (hg : ArgsAt C s.mem g (n.g.map nw)) (hgb : g.toNat + 4 * n.g.length ≤ nf.toNat) :
    wp (Nm.l_nf_add C nf (nw n.a) (nw n.k) g (nw n.g.length)) (fun _ s' => s'.ffi = s.ffi ∧ NfAt C s'.mem nf (add n l) ∧ Fr nf s.mem s'.mem) X s := by
  have al := hP.al; have lo := hP.lo; have fit := h.fit
  have e4 := p4 (nf := nf) (by omega)
  have na : n.a < 2 ^ 32 := by have := hn.a; omega
  have nk : n.k < 2 ^ 32 := by have := hn.k; omega
  have ngl : n.g.length < 2 ^ 32 := by have := srt_len (b := 0) hn.srt fun z hz => ⟨Nat.zero_le _, (hn.g z hz).2⟩; omega
  have ngz : ∀ z ∈ n.g, z < 2 ^ 32 := fun z hz => by have := (hn.g z hz).2; omega
  show wp (Nm.s_nf_add C nf (nw n.a) (nw n.k) g (nw n.g.length)).1 _ _ _
  dsimp only [Nm.s_nf_add]
  have z0 : nw n.a ||| nw n.k = 0 ↔ n.a = 0 ∧ n.k = 0 := by
    show nw n.a ||| nw n.k = 0#64 ↔ _
    rw [BitVec.or_eq_zero_iff, show (0#64 : W) = nw 0 from rfl, nw_eq na (by decide), nw_eq nk (by decide)]
  refine wp_ite (fun q => wp_pure ⟨rfl, ?_, Fr.refl _ _⟩) fun q => ?_
  · have : add n l = l := by unfold add; rw [ite_eq_left (z0.mp q)]
    rw [this]; exact h
  have q := fun e => q (z0.mpr e)
  have eEnd : nf + 4 + nw (4 * (enc l).length) = slot4 (nf + 4) (enc l).length := rfl
  refine wp_ev (a := nw (4 * (enc l).length)) h.len ?_
  rw [eEnd]
  -- the scan
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ (done rest : List Tm), SI C nf l n B s s' done rest ∧
    vs = [slot4 (nf + 4) (enc l).length, slot4 (nf + 4) (enc done).length, nf, nw n.a, nw n.k, g, nw n.g.length]) ?_
    ⟨[], l, ⟨rfl, rfl, rfl, hl, h.at_, h.len, Fr.refl _ _, rfl⟩, by rw [show (enc []).length = 0 from rfl, slot4_zero]⟩))
  rintro vs s1 ⟨done, rest, hS, rfl⟩
  have eE := slot4_toNat (b := nf + 4) (j := (enc l).length) (n := (enc l).length) (by omega) (Nat.le_refl _)
  cases rest with
  | nil =>
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hS
    rw [List.append_nil] at i3 i4 i5
    refine ⟨0, by show some _ = some _; rw [i3]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    have ha : add n l = done ++ [n] := by
      unfold add; rw [ite_eq_right q, i2, ite_eq_right (by simp [scan]), i1]; simp [scan]
    -- the new term
    have eT : slot4 (nf + 4) (enc l).length + 12 + nw n.g.length <<< (2 : Nat) = slot4 (nf + 4) ((enc l).length + 3 + n.g.length) := by
      rw [slot4_12, slot4_add, slot4_shift, nw_toNat ngl, slot4_add]
    show wp (if (150322806784 : W) ≤ slot4 (nf + 4) (enc l).length + 12 + nw n.g.length <<< (2 : Nat) then _ else _) _ _ _
    rw [eT]
    refine wp_ite (fun _ => wp_throw (hX _)) fun c => ?_
    have fT : nf.toNat + 4 + 4 * ((enc l).length + 3 + n.g.length) < PEND := by
      have e := slot4_toNat (b := nf + 4) (j := (enc l).length + 3 + n.g.length) (n := (enc l).length + 3 + n.g.length)
        (by have := nf.isLt; omega) (Nat.le_refl _)
      rw [BitVec.le_def, e, show (150322806784 : W).toNat = PEND from rfl] at c; omega
    rw [← i3] at fT ⊢
    have lo32nw : ∀ {x : Nat}, x < 2 ^ 32 → lo32 (nw x) = nw x := fun hx => lo32_small (by rw [nw_toNat hx]; exact hx)
    obtain ⟨m1, a1, a2, a3, a4⟩ := snoc2 (v := nw n.a) hP i5 (lo32nw na) (by omega)
    obtain ⟨m2, b1, b2, b3, b4⟩ := snoc2 (v := nw n.k) hP a2 (lo32nw nk) (by simp only [List.length_append, List.length_singleton]; omega)
    obtain ⟨m3, c1, c2, c3, c4⟩ := snoc2 (v := nw n.g.length) hP b2 (lo32nw ngl) (by simp only [List.length_append, List.length_singleton]; omega)
    have l1 : (enc done ++ [nw n.a]).length = (enc done).length + 1 := by simp
    have l2 : (enc done ++ [nw n.a] ++ [nw n.k]).length = (enc done).length + 2 := by simp
    rw [l1, ← slot4_add] at b1
    rw [l2, ← slot4_add] at c1
    refine wp_upd (m := m1) (by exact a1) (wp_upd (m := m2) (by exact b1) (wp_upd (m := m3) (by exact c1) (wp_popS (wp_seqS ?_))))
    have fr3 := (i7.trans a4).trans (b4.trans c4)
    -- the guard
    refine wp_while (fun vs s' => ∃ i, i ≤ n.g.length ∧
      vs = [nw (4 * i), slot4 (nf + 4) (enc done).length, slot4 (nf + 4) (enc done).length, nf, nw n.a, nw n.k, g, nw n.g.length] ∧
      ArgsAt C s'.mem (nf + 4) (enc done ++ [nw n.a] ++ [nw n.k] ++ [nw n.g.length] ++ (n.g.take i).map nw) ∧
      ld32 C s'.mem nf = some (nw (4 * (enc l).length)) ∧ Fr nf s.mem s'.mem ∧ s'.ffi = s.ffi) ?_
      ⟨0, Nat.zero_le _, rfl, by simpa using c2, (c3.trans (b3.trans a3)).trans i6, fr3, i8⟩
    rintro vs s2 ⟨i, hi, rfl, j1, j2, j3, j4⟩
    have e1 : (nw (4 * i)).toNat = 4 * i := by simp only [nw, BitVec.toNat_ofNat]; omega
    have e2 : (nw n.g.length <<< (2 : Nat)).toNat = 4 * n.g.length := by
      rw [BitVec.toNat_shiftLeft, nw_toNat ngl, Nat.shiftLeft_eq]; omega
    have ci : nw (4 * i) < nw n.g.length <<< (2 : Nat) ↔ i < n.g.length := by rw [BitVec.lt_def, e1, e2]; omega
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · have hi' : ¬ i < n.g.length := fun hi' => by
        have : (if nw (4 * i) < nw n.g.length <<< (2 : Nat) then (1 : W) else 0) = 0 := e
        rw [ite_eq_left (ci.mpr hi')] at this; exact absurd this (by decide)
      rw [List.take_of_length_le (by omega)] at j1
      have eL : enc (done ++ [n]) = enc done ++ [nw n.a] ++ [nw n.k] ++ [nw n.g.length] ++ n.g.map nw := by
        rw [enc_append]; simp [enc, tmW]
      rw [← eL] at j1
      have len2 : (enc (done ++ [n])).length = (enc done).length + 3 + n.g.length := by rw [eL]; simp; omega
      have hw : nw (4 * (enc l).length) + 12 + nw n.g.length <<< (2 : Nat) = nw (4 * (enc (done ++ [n])).length) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, e2, len2, i3, show (12 : W).toNat = 12 from rfl]
        simp only [nw, BitVec.toNat_ofNat]; omega
      have dn : C.dom (align8 nf) = true := hP.dom _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)
      obtain ⟨m4, d1, d2, d3, d4⟩ := st32_frame (C := C) (m := s2.mem) (nw (4 * (enc (done ++ [n])).length)) (a := nf) (by omega) dn
      refine wp_ev (a := nw (4 * (enc l).length)) (by exact j2) (wp_upd (m := m4) (by exact hw ▸ d1) (wp_pure ⟨j4, ?_, ?_⟩))
      · rw [ha]
        refine ⟨by rw [d2]; exact congrArg some (lo32_small (by simp only [nw, BitVec.toNat_ofNat]; omega)), ?_, by rw [len2]; omega⟩
        exact j1.congr fun a a1 a2 a3 => d3 a a1 (ne_of_toNat (by omega))
      · exact j3.trans fun a ha => d4 a (ne_of_toNat (by rw [align8_toNat]; omega))
    · have hi' : i < n.g.length := Decidable.byContradiction fun hi' => e (by
        show (if nw (4 * i) < nw n.g.length <<< (2 : Nat) then (1 : W) else 0) = 0
        rw [ite_eq_right fun q => hi' (ci.mp q)])
      have rg := (j3.args al hg (by rw [List.length_map]; exact hgb)).rd i _ (map_getElem hi')
      have bz := ngz _ (List.getElem_mem hi')
      have ll : (enc done ++ [nw n.a] ++ [nw n.k] ++ [nw n.g.length] ++ (n.g.take i).map nw).length = (enc done).length + 3 + i := by
        simp [List.length_take]; omega
      obtain ⟨m4, d1, d2, d3, d4⟩ := snoc2 (v := nw n.g[i]) hP j1 (lo32nw bz) (by rw [ll]; omega)
      rw [ll, ← slot4_add, ← slot4_add] at d1
      refine wp_ev (a := nw n.g[i]) (by exact rg) (wp_upd (m := m4) (by exact d1) (wp_pure ⟨i + 1, hi', ?_, ?_, d3.trans j2, j3.trans d4, j4⟩))
      · have : nw (4 * i) + 4 = nw (4 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, e1, show (4 : W).toNat = 4 from rfl]; simp only [nw, BitVec.toNat_ofNat]; omega
        show [nw (4 * i) + 4, _, _, _, _, _, _, _] = _
        rw [this]
      · have : (n.g.take (i + 1)).map nw = (n.g.take i).map nw ++ [nw n.g[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi', List.map_append]; rfl
        rw [this, ← List.append_assoc]; exact d2
  | cons t rest =>
    obtain ⟨r1, r2, r3, r4⟩ := at_term hS.at_
    have hl' := hS.len; rw [glen] at hl'
    have ed := slot4_toNat (b := nf + 4) (j := (enc done).length) (n := (enc l).length) (by omega) (by omega)
    have ht := hS.ok t (by simp)
    have ta : t.a < 2 ^ 32 := by rcases ht.a with e | e <;> omega
    have tk : t.k < 2 ^ 32 := by have := ht.k; omega
    have tgl : t.g.length < 2 ^ 32 := by omega
    have tgz : ∀ z ∈ t.g, z < 2 ^ 32 := fun z hz => by have := (ht.g z hz).2; omega
    have cl : slot4 (nf + 4) (enc done).length < slot4 (nf + 4) (enc l).length := by rw [BitVec.lt_def, ed, eE]; omega
    refine ⟨1, congrArg some (ite_eq_left cl), fun e => absurd e (by decide), fun _ => ?_⟩
    have cD : nw t.a = 4294967295 ↔ t.a = D := nw_eq (b := D) ta (by decide)
    have c0 : ∀ {x : Nat}, x < 2 ^ 32 → (nw x = 0 ↔ x = 0) := fun hx => nw_eq (b := 0) hx (by decide)
    have c1 : (if nw t.a = nw n.a then (1 : W) else 0) ||| (if nw n.a = 0 then 1 else 0) = 0 ↔ ¬ (t.a = n.a ∨ n.a = 0) := by
      rw [or01, nw_eq ta na, c0 na]
    have c2 : (if nw t.a = nw n.a then (1 : W) else 0) ||| (if nw t.a = 0 then 1 else 0) = 0 ↔ ¬ (t.a = n.a ∨ t.a = 0) := by
      rw [or01, nw_eq ta na, c0 ta]
    have rg := hS.fr.args al hg (by rw [List.length_map]; exact hgb)
    refine wp_ev (a := nw t.a) (by exact r1) (wp_ev (a := nw t.k) (by exact r2) (wp_ev (a := nw t.g.length) (by exact r3) (wp_popS ?_)))
    -- the state behind the term
    refine wp_seqI (fun vs s2 => ∃ t' : Tm, t'.g = t.g ∧ SI C nf l n B s s2 (done ++ [t']) rest ∧
      vs = [nw t.g.length, nw t.k, nw t.a, slot4 (nf + 4) (enc l).length, slot4 (nf + 4) (enc done).length, nf, nw n.a, nw n.k, g, nw n.g.length]) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨t', e, h', rfl⟩
      have eN := next_at (nf := nf) (done := done) (t := t') (by rw [e]; exact tgl)
      rw [e] at eN
      exact wp_pure ⟨_, _, h', congrArg (fun z => [slot4 (nf + 4) (enc l).length, z, nf, nw n.a, nw n.k, g, nw n.g.length]) eN⟩
    refine wp_ite (fun cd => ?_) fun cd => ?_
    case refine_2 =>
      have hd := cD.mp (Decidable.not_not.mp cd)
      exact wp_pure ⟨t, rfl, hS.skip (by rw [scan, ite_eq_left hd]) rfl rfl, rfl⟩
    have hd : t.a ≠ D := fun e => cd (cD.mpr e)
    -- the second question
    refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ ¬ (n.k ≤ t.k ∧ (t.a = n.a ∨ n.a = 0) ∧ sub t.g n.g = true) ∧
      vs = [nw t.g.length, nw t.k, nw t.a, slot4 (nf + 4) (enc l).length, slot4 (nf + 4) (enc done).length, nf, nw n.a, nw n.k, g, nw n.g.length]) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨hm, hf, hno, rfl⟩
      have skip : ¬ (t.k ≤ n.k ∧ (t.a = n.a ∨ t.a = 0) ∧ sub n.g t.g = true) → ∀ s3 : St σ, s3.mem = s1.mem → s3.ffi = s1.ffi →
          SI C nf l n B s s3 (done ++ [t]) rest := fun h2 s3 e1 e2 =>
        hS.skip (by rw [scan, ite_eq_right hd, ite_eq_right hno, ite_eq_right h2]) e1 e2
      refine wp_ite (fun ck => ?_) fun ck => wp_pure ⟨t, rfl, skip (fun q => ck ((nw_le tk nk).mpr q.1)) _ hm hf, rfl⟩
      refine wp_ite (fun ca => wp_pure ⟨t, rfl, skip (fun q => c2.mp ca q.2.1) _ hm hf, rfl⟩) fun ca => ?_
      have ca := Decidable.not_not.mp fun q => ca (c2.mpr q)
      refine wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => nf_subset_wp (s := s2.dec) (g := n.g) (g' := t.g) (by rw [show s2.dec.mem = s1.mem from hm]; exact rg)
        (by rw [show s2.dec.mem = s1.mem from hm]; exact r4) rfl rfl ngz tgz ngl tgl) ?_
      rintro w s3 - ⟨e1, e2, e3⟩
      have e1 : s3.mem = s1.mem := e1.trans hm
      have e2 : s3.ffi = s1.ffi := e2.trans hf
      refine wp_ite (fun cw => wp_pure ⟨t, rfl, skip (fun q => by rw [e3.mp cw] at q; exact nomatch q.2.2) _ e1 e2, rfl⟩) fun cw => ?_
      have hsub : sub n.g t.g = true := by cases hh : sub n.g t.g with | true => rfl | false => exact absurd (e3.mpr hh) cw
      obtain ⟨m', g1, g2⟩ := hS.drop hP fit (by rw [scan, ite_eq_right hd, ite_eq_right hno, ite_eq_left ⟨(nw_le tk nk).mp ck, ca, hsub⟩])
      exact wp_upd (m := m') (by rw [e1]; exact g1) (wp_pure ⟨⟨D, t.k, t.g⟩, rfl, g2 _ rfl e2, rfl⟩)
    -- the first question
    refine wp_ite (fun ck => ?_) fun ck => wp_pure ⟨rfl, rfl, fun q => ck ((nw_le nk tk).mpr q.1), rfl⟩
    refine wp_ite (fun ca => wp_pure ⟨rfl, rfl, fun q => c1.mp ca q.2.1, rfl⟩) fun ca => ?_
    have ca := Decidable.not_not.mp fun q => ca (c1.mpr q)
    refine wp_callC (N := s1.dec.clock) (Nat.le_refl _) (fun _ => nf_subset_wp (s := s1.dec.dec) (g := t.g) (g' := n.g) r4 rg rfl rfl tgz ngz tgl ngl) ?_
    rintro w s3 - ⟨e1, e2, e3⟩
    refine wp_ite (fun cw => wp_pure ⟨e1, e2, fun q => (by rw [e3.mp cw] at q; exact nomatch q.2.2), rfl⟩) fun cw => ?_
    have hsub : sub t.g n.g = true := by cases hh : sub t.g n.g with | true => rfl | false => exact absurd (e3.mpr hh) cw
    have hs : scan n (t :: rest) = (t :: rest, true) := by rw [scan, ite_eq_right hd, ite_eq_left ⟨(nw_le nk tk).mp ck, ca, hsub⟩]
    have ha : add n l = done ++ t :: rest := by
      unfold add; rw [ite_eq_right q, hS.snd, hs, ite_eq_left rfl, hS.fst, hs]
    refine wp_pure ⟨e2.trans hS.ffi, ?_, by rw [e1]; exact hS.fr⟩
    rw [ha, show s3.mem = s1.mem from e1]
    exact ⟨by rw [hS.len]; exact hS.hd, hS.at_, by rw [hS.len]; exact fit⟩
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.nf_add_wp
