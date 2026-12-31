import ConPanqueque.Lift.Trial.Utf8

/-!
# Trial: the byte array of a string

**`blob_new_eng`**: `blob_mk` at bytes is a step of the literal store; **`str_to_bytes_eng`**: `str_to_bytes` is `strBytesM`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat slot4 slot4_shift slot4_toNat addK ld32_congr lo32_small)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K rowD internV strBytesM)

variable {σ : Type}

/-- **A new array of bytes is what `putLit` gives.** -/
theorem LitA.bytes {C : Ctx} {m : W → W} {a : Atoms} {N keep nb e : Nat} {off : Nat → Nat} {L : Nat → List Nat} {P : Nat → Nat} {F : Nat → Bool} {B : Nat → List Nat}
    (h : LitA a N L nb F B) (hB : BigC C m N off L keep) (hL : BlobC C m nb P F B e) {d : ByteArray} {s s' : St σ} {w : W} (hs : s.mem = m)
    (hp : BlPost C nb P F B e true (d.data.toList.map UInt8.toNat) s w s') :
    ∃ x a' nb' P' F' B' e', putLit a 5 (blobU a) (.byteArrayVal d) = .ok ((5, x), a') ∧ w = nw x ∧ x < 2 ^ 32 ∧ a'.litR 5 x ∧ LitA a' N L nb' F' B' ∧ BlobC C s'.mem nb' P' F' B' e' ∧
      (a' = a ∨ ∃ v, a' = pushLit a 5 x v) := by
  subst hs
  have hn0 := hL.n0; have hn1 := hL.n1
  have hI := fun k x k' x' (h1 : a.litR k x) (h2 : a.litR k' x') q => h.inj hB hL h1 h2 q
  obtain ⟨-, -, ⟨j, j0, j1, j2, j3, rfl, j4⟩ | ⟨g1, rfl, g2, e', g3⟩⟩ := hp
  · obtain ⟨d', d1, d2⟩ := h.bytV j j0 j1 j2
    have hr := (h.byt j).mpr ⟨⟨j0, j1⟩, j2⟩
    have : d' = d := by
      rw [d2] at j3
      have := map_byte_inj j3
      cases d' with | mk x => cases d with | mk y => exact congrArg ByteArray.mk (Array.toList_inj.mp this)
    exact ⟨j, a, nb, P, F, B, e, putLit_old' hI hr (by rw [d1, this]), rfl, by omega, hr, h, j4, .inl rfl⟩
  · have hU : Least (blobU a) nb := ⟨hn0, fun c => by
      rcases c with c | c
      · have := ((h.str _).mp c).1; omega
      · have := ((h.byt _).mp c).1; omega, fun y y0 y1 => by
      cases c : F y with
      | true => exact .inr ((h.byt y).mpr ⟨⟨y0, y1⟩, c⟩)
      | false => exact .inl ((h.str y).mpr ⟨⟨y0, y1⟩, c⟩)⟩
    have hno : ∀ k' x', a.litR k' x' → a.lit k' x' ≠ .byteArrayVal d := fun k' x' c1 c2 => by
      rcases h.oth _ _ c1 with rfl | rfl | rfl | rfl
      · rw [h.natV _ ((h.nat _).mp c1)] at c2; exact nomatch c2
      · have := (h.big _).mp c1; rw [h.bigV _ this.1 this.2] at c2; exact nomatch c2
      · obtain ⟨q1, q2⟩ := (h.str _).mp c1
        obtain ⟨z, z1, -⟩ := h.strV _ q1.1 q1.2 q2
        rw [z1] at c2; exact nomatch c2
      · obtain ⟨q1, q2⟩ := (h.byt _).mp c1
        obtain ⟨z, z1, z2⟩ := h.bytV _ q1.1 q1.2 q2
        rw [z1] at c2
        obtain rfl := Literal.byteArrayVal.inj c2
        exact g1 x' q1.1 q1.2 ⟨q2, z2⟩
    refine ⟨nb, _, nb + 1, _, _, _, e', putLit_new hno hU, rfl, by omega, .inl ⟨rfl, rfl⟩, ?_, g3, .inr ⟨_, rfl⟩⟩
    have old : ∀ k' x', ¬ (k' = 5 ∧ x' = nb) → (pushLit a 5 nb (.byteArrayVal d)).lit k' x' = a.lit k' x' ∧ ((pushLit a 5 nb (.byteArrayVal d)).litR k' x' ↔ a.litR k' x') := fun k' x' q =>
      ⟨ite_eq_right q, ⟨fun c => c.resolve_left q, .inr⟩⟩
    have new : (pushLit a 5 nb (.byteArrayVal d)).lit 5 nb = .byteArrayVal d := ite_eq_left ⟨rfl, rfl⟩
    constructor
    · exact fun x => (old 2 x (by omega)).2.trans (h.nat x)
    · exact fun x hx => (old 2 x (by omega)).1.trans (h.natV x hx)
    · exact fun x => (old 3 x (by omega)).2.trans (h.big x)
    · exact fun x h1 h2 => (old 3 x (by omega)).1.trans (h.bigV x h1 h2)
    · intro x
      rw [(old 4 x (by omega)).2, h.str]
      by_cases c : x = nb
      · subst c; simp
      · rw [ite_eq_right c]; exact ⟨fun ⟨q, q'⟩ => ⟨by omega, q'⟩, fun ⟨q, q'⟩ => ⟨by omega, q'⟩⟩
    · intro x h1 h2 h3
      by_cases c : x = nb
      · subst c; rw [ite_eq_left rfl] at h3; exact nomatch h3
      · rw [ite_eq_right c] at h3 ⊢
        rw [(old 4 x (by omega)).1]; exact h.strV x h1 (by omega) h3
    · intro x
      by_cases c : x = nb
      · subst c; rw [ite_eq_left rfl]; exact ⟨fun _ => ⟨by omega, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
      · rw [(old 5 x (by omega)).2, h.byt, ite_eq_right c]; exact ⟨fun ⟨q, q'⟩ => ⟨by omega, q'⟩, fun ⟨q, q'⟩ => ⟨by omega, q'⟩⟩
    · intro x h1 h2 h3
      by_cases c : x = nb
      · subst c; exact ⟨d, new, ite_eq_left rfl⟩
      · rw [ite_eq_right c] at h3 ⊢
        rw [(old 5 x (by omega)).1]; exact h.bytV x h1 (by omega) h3
    · intro k' x' c
      rcases c with ⟨rfl, -⟩ | c
      · exact .inr (.inr (.inr rfl))
      · exact h.oth k' x' c

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`blob_mk` at bytes** is a step of the literal store. -/
theorem blob_new_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hBl : DomBl C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {d : ByteArray} {p : W} {l : List Nat}
    (hd : d.data.toList.map UInt8.toNat = l) (hp : ArgsAt C s.mem p (l.map nw)) (hlen : l.length < 2 ^ 32) (hap : 132070244352 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 172335562752) :
    wp (Nm.l_blob_mk C 1 p (nw l.length)) (fun w s' => ∃ x a' ty', putLit fs.atoms 5 (blobU fs.atoms) (.byteArrayVal d) = .ok ((5, x), a') ∧ w = nw x ∧ x < 2 ^ 32 ∧ a'.litR 5 x ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  have hr := h.rep
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := hr.2.2
  have hf : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  refine (blob_mk_wp hD.reg hBl hX h2 hf (f := true) hp hlen (fun x hx => ?_) hap).imp ?_ fun _ _ _ x => x
  · rw [← hd] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_trans (UInt8.toNat_lt y) (by decide)
  intro w s' hw
  rw [← hd] at hw
  obtain ⟨x, a', nb', P', F', B', e', g1, g2, g3, g4, g5, g6, g7⟩ := h3.bytes h1 h2 rfl hw
  obtain ⟨w1, w2, -⟩ := hw
  have hx : fs.atoms.Ext a' := (putLit_ok (fun _ h => .inr h) g1).1
  have nb2 : ∀ q : W, BlOwn q → LtA q := fun q c => .inr (.inr (.inl c))
  have o1 : ∀ q, LvA q → s'.mem q = s.mem q := fun q c => w2 q fun d => LvA.nlt c (nb2 q d)
  have o3 : ∀ q, BigOwn q → s'.mem q = s.mem q := fun q c => w2 q fun d => by
    have := bigOwn_range c
    rcases d with d | d | d | d
    · omega
    · omega
    · have := ownL d; omega
    · omega
  have hR' : Reps C s'.mem a' := by
    rcases g7 with rfl | ⟨v, rfl⟩
    · exact hr.1.frame hD o1
    · exact Reps.push (hr.1.frame hD o1) _ _ _
  obtain ⟨ty', q⟩ := h.atoms' hV w1 hx (a' := a') (hr.next hR' hx (fun q c => o1 q (.inr (.inl c.ls))) ⟨N, off, L, nb', P', F', B', e', h1.frame hD.reg o3, g6, g5⟩)
    fun q c => w2 q fun d => c (.inr (nb2 q d))
  exact ⟨x, a', ty', g1, g2, g3, g4, q⟩

set_option maxHeartbeats 4000000 in
/-- **`str_to_bytes`**. -/
theorem str_to_bytes_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hBl : DomBl C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x : Nat} (hl : fs.atoms.litR 4 x) :
    wp (Nm.l_str_to_bytes C (nw x)) (fun y s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => strBytesM litOps 4 x fs = .ok (v, fs') ∧ VOK fs' v ∧ y = I'.V v) s') X s := by
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.str x).mp hl
  obtain ⟨st, s1, s2⟩ := h3.strV x x0 x1 x2
  have n1 := h2.n1; have e2 := h2.e2; have e0 := h2.e0
  obtain ⟨r1, r2, r3⟩ := h2.rg x x0 x1
  obtain ⟨a1, a2, a3⟩ := h2.adr x0 x1
  have hb := bli_toNat (i := x) (by omega)
  have hel := h2.el x x0 x1
  have uL := UB_nat
  have hlt : ∀ v ∈ B x, v < 1114112 := fun v hv => by
    rw [s2] at hv
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
    exact char_lt c
  dsimp only [Nm.l_str_to_bytes, Nm.s_str_to_bytes]
  refine wp_retS (wp_call ?_)
  dsimp only [Nm.l_blob_ptr, Nm.s_blob_ptr]
  refine wp_ev (a := nw (P x)) ?_ (wp_pure (wp_ev (a := nw (B x).length) ?_ (wp_ite (fun _ => wp_throw (hX _)) fun q => ?_)))
  · show ld64 C s.mem (bli x) = _
    rw [ld64, ite_eq_left (hBl.pool _ (by omega) (by omega) (by omega)), h2.row x x0 x1]
  · show ld32 C s.mem _ = _
    rw [ld32_eq C _ (by omega), align8_lo (by omega), ite_eq_left (hBl.pool _ (by omega) (by omega) (by omega)), ite_eq_left (by omega), h2.hd x x0 x1, hdW,
      lo32_or_shl (by rw [nw_toNat (by omega)]; omega)]
  have hn : (nw (B x).length).toNat = (B x).length := nw_toNat (by omega)
  have hcap : (B x).length ≤ 262144 := by
    rw [BitVec.lt_def, hn, show (262144 : W).toNat = 262144 from rfl] at q; omega
  clear q
  generalize hcs : B x = cs at *
  have hfl : ∀ i, ((cs.take i).flatMap encN).length ≤ 4 * i := fun i => Nat.le_trans (flat_len _) (Nat.mul_le_mul_left _ (by rw [List.length_take]; omega))
  refine wp_popS (wp_seqI (fun vs s' => vs = [slot4 UB (cs.flatMap encN).length, nw cs.length, nw cs.length, nw (P x), nw x] ∧ UtfM C s.mem s'.mem (cs.flatMap encN) ∧ s'.ffi = s.ffi) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i, i ≤ cs.length ∧ vs = [slot4 UB ((cs.take i).flatMap encN).length, nw i, nw cs.length, nw (P x), nw x] ∧ UtfM C s.mem s'.mem ((cs.take i).flatMap encN) ∧
      s'.ffi = s.ffi) ?_ ⟨0, Nat.zero_le _, by rw [List.take_zero]; exact congrArg (· :: _) (slot4_zero UB).symm, ⟨by rw [List.take_zero]; exact ⟨by decide, by decide, fun j y hy => nomatch hy⟩, fun q _ => rfl⟩, rfl⟩
    rintro _ s' ⟨i, hi, rfl, u1, u2⟩
    have hin : (nw i).toNat = i := nw_toNat (by omega)
    have lt : nw i < nw cs.length ↔ i < cs.length := by rw [BitVec.lt_def, hin, hn]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : i = cs.length := by
        have q : ¬ i < cs.length := fun c => by
          have q : (if nw i < nw cs.length then (1 : W) else 0) = 0 := q
          rw [ite_eq_left (lt.mpr c)] at q; exact absurd q (by decide)
        omega
      subst this
      rw [List.take_length] at u1 ⊢
      exact ⟨rfl, u1, u2⟩
    · have hi' : i < cs.length := Decidable.byContradiction fun c => q (by show (if nw i < nw cs.length then (1 : W) else 0) = 0; exact ite_eq_right fun d => c (lt.mp d))
      obtain ⟨v, hv⟩ : ∃ v, cs[i]? = some v := ⟨_, List.getElem?_eq_getElem hi'⟩
      have hvm : v < 1114112 := hlt v (List.mem_of_getElem? hv)
      have hrd : ld32 C s'.mem (nw (P x) + 8 + nw i <<< (2 : Nat)) = some (nw v) := by
        have ha3 := a3 i (Nat.le_of_lt hi')
        rw [slot4_shift, hin, ← (hel i v hv).1]
        have := align8_toNat (slot4 (nw (P x) + 8) i)
        exact ld32_congr (by omega) (u1.2 _ (by omega))
      have tk : (cs.take (i + 1)).flatMap encN = (cs.take i).flatMap encN ++ encN v := by
        rw [List.take_add_one, hv]; simp
      refine wp_ev (a := nw v) (by exact hrd) (wp_popS (wp_seqI (fun vs s2 => vs = [nw v, slot4 UB ((cs.take (i + 1)).flatMap encN).length, nw i, nw cs.length, nw (P x), nw x] ∧
        UtfM C s.mem s2.mem ((cs.take (i + 1)).flatMap encN) ∧ s2.ffi = s.ffi) ?_ ?_))
      · refine enc_wp (s := s'.dec) hD.reg u1 hvm (by have := hfl i; omega) fun m' hm' => ?_
        rw [← tk] at hm' ⊢
        exact ⟨rfl, hm', u2⟩
      · rintro _ s2 ⟨rfl, v1, v2⟩
        refine wp_pure ⟨i + 1, hi', ?_, v1, v2⟩
        have : nw i + 1 = nw (i + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hin, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
        rw [← this]; rfl
  · rintro _ s3 ⟨rfl, u1, u2⟩
    have hfl := hfl cs.length
    rw [List.take_length] at hfl
    have hdb : st.toUTF8.data.toList.map UInt8.toNat = cs.flatMap encN := by rw [utf8_eq, s2]
    generalize cs.flatMap encN = out at *
    obtain ⟨ty1, hst⟩ := EPre.scratch hV h (s' := s3) (by rw [u2]; exact .refl _) fun q hq => u1.2 q (by omega)
    have el : (slot4 UB out.length - 149254307840) >>> (2 : Nat) = nw out.length := by
      have e1 := slot4_toNat (b := UB) (j := out.length) (n := out.length) (by omega) (Nat.le_refl _)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, e1, uL, Nat.shiftRight_eq_div_pow, nw_toNat (by omega), show (149254307840 : W).toNat = 149254307840 from rfl]; omega
    show wp ((Nm.l_blob_mk C 1 149254307840 ((slot4 UB out.length - 149254307840) >>> (2 : Nat))).call _ _) _ _ _
    rw [el]
    refine wp_call ((blob_new_eng (s := s3.dec) hV hBl hst.pre.dec hdb u1.1 (by omega) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s4 ⟨y, a', ty', g1, rfl, g3, g4, g5⟩
    refine wp_popS (wp_call ((intern_lit_eng (s := s4.dec) hV g5.pre.dec (k := 5) (by decide) g3 g4).imp (fun z s5 hr5 => wp_pure ?_) fun _ _ _ x => wp_throw x))
    refine ERes.after (hst.trans g5) (hr5.imp ?_)
    rintro v fs' I' ⟨q1, q2, -, q3⟩
    refine ⟨?_, q2, q3⟩
    have : litOps.strBytes fs.atoms 4 x = .ok ((5, y), a') := by
      dsimp only [litOps]; rw [s1]; exact g1
    unfold strBytesM; rw [this]; exact q1
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.str_to_bytes_eng
