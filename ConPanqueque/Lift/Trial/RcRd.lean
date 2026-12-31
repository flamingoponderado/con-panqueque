import ConPanqueque.Lift.Trial.LnBv
import ConPanqueque.Lift.Trial.LnConst
import ConPanqueque.Lift.Trial.LnAs

/-!
# Trial: the pieces of the records' readers

The text may stand anywhere (the input, or a saved copy) outside the words `F` that the reader writes.  **`rd_a`**: a number.  **`arr_a`**: a list of indices.  **`bool_a`**: a truth value.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Front
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche.Json

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The words of the text. -/
def InR (p : W) (n : Nat) (q : W) : Prop := p.toNat ≤ q.toNat + 7 ∧ q.toNat < p.toNat + n

theorem Bt_in {m m' : W → W} {p : W} {n : Nat} (hl : p.toNat + n + 64 < 2 ^ 64) (h : ∀ q, InR p n q → m' q = m q) {k : Nat} (hk : k < n) : Bt m' p k = Bt m p k := by
  have e := off_nat (p := p) (k := k) (by omega)
  have a := align8_toNat (p + nw k)
  unfold Bt byt; rw [h _ ⟨by omega, by omega⟩]

/-- What is read in `m` is the text of `m0`. -/
structure RdG (C : Ctx) (p : W) (n : Nat) (m0 m : W → W) : Prop where
  ok : RdOk C p n
  same : ∀ q, InR p n q → m q = m0 q

section
variable {m0 m : W → W} {p : W} {n : Nat}

theorem RdG.lt (h : RdG C p n m0 m) : p.toNat + n + 64 < 2 ^ 64 := h.ok.lt
theorem RdG.bt (h : RdG C p n m0 m) {k : Nat} (hk : k < n) : Bt m p k = Bt m0 p k := Bt_in h.lt h.same hk

theorem RdG.w (h : RdG C p n m0 m) {q : W} {d : Nat} (hq : q = p + nw d) {c : W} (o : Nat) (hc : c = nw o) (ho : o % 8 = 0) (hd : d + o < n) :
    ld64 C m ((q &&& 18446744073709551608) + c) = some (wd m0 p d o) := by
  rw [h.ok.w hq o hc ho hd]
  have hl := h.lt
  have e2 := off_nat (p := p) (k := d + o) (by omega)
  have e1 := off_nat (p := p) (k := d) (by omega)
  have := align8_toNat (p + nw (d + o))
  unfold wd
  rw [al_add ho (by omega), nw_add, h.same _ ⟨by omega, by omega⟩]

theorem RdG.w0 (h : RdG C p n m0 m) {q : W} {d : Nat} (hq : q = p + nw d) (hd : d < n) : ld64 C m (q &&& 18446744073709551608) = some (wd m0 p d 0) := by
  have := h.w hq (c := 0) 0 rfl rfl hd
  rwa [show (q &&& 18446744073709551608) + (0 : W) = q &&& 18446744073709551608 from BitVec.add_zero _] at this

theorem RdG.b (h : RdG C p n m0 m) {q : W} {d : Nat} (hq : q = p + nw d) (hd : d < n) : ld8 C m q = some (nw (Bt m0 p d)) := by
  rw [← h.bt hd]; exact h.ok.b hq hd

theorem RdG.win {mm : W → W} (h : RdG C p n m0 mm) {m : W → W} {q : W} {d : Nat} (hq : q = p + nw d) (o o' : Nat) (ho : o % 8 = 0) (e : o' = o + 8) (hd : d + o < n) :
    (wd m p d o >>> ((q &&& 7) <<< (3 : Nat)).toNat ||| wd m p d o' <<< (1 : Nat) <<< (63 ^^^ (q &&& 7) <<< (3 : Nat)).toNat).toNat = W8 (Bt m p) (d + o) := h.ok.win hq o o' ho e hd
end

/-- What the reader leaves: all but the words `F`. -/
structure FF (F : W → Prop) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q, ¬ F q → s'.mem q = s.mem q

theorem FF.refl {F : W → Prop} {s s' : St σ} (h1 : s'.mem = s.mem) (h2 : s'.ffi = s.ffi) : FF F s s' := ⟨h2, fun _ _ => by rw [h1]⟩
theorem FF.trans {F : W → Prop} {s s' s'' : St σ} (h : FF F s s') (h' : FF F s' s'') : FF F s s'' := ⟨h'.ffi.trans h.ffi, fun q hq => (h'.same q hq).trans (h.same q hq)⟩

/-- **The text of a record** at `p`, up to a zero byte at `z`, outside the words `F`. -/
structure RcC (C : Ctx) (X : MlS → W → St σ → Prop) (F : W → Prop) (p : W) (n z : Nat) (s : St σ) : Prop where
  A : DomAll C
  P : ∀ s, X (nm [69, 114, 114]) 15 s
  cap : ∀ s, X (nm [69, 114, 114]) 11 s
  dec : ∀ s, X (nm [69, 114, 114]) 17 s
  ok : RdOk C p n
  dis : ∀ q, InR p n q → ¬ F q
  zn : z + 64 ≤ n
  z0 : Bt s.mem p z = 0
  q : F 68719483392

section
variable {F : W → Prop} {p : W} {n z : Nat} {s s' : St σ} {l : List UInt8} {d : Nat} {q : W} {Q : W → St σ → Prop}

theorem RcC.rd (h : RcC C X F p n z s) (hq : FF F s s') : RdG C p n s.mem s'.mem := ⟨h.ok, fun q hi => hq.same q (h.dis q hi)⟩

/-- **A number after the text `l`.** -/
theorem rd_a (h : RcC C X F p n z s) (hq : FF F s s') (T : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hK : ∀ s'' v Y e, IntText Y v → v < 100000000000000 → At (Bt s.mem p) (l ++ Y) e → e ≤ z → s''.mem 68719483392 = p + nw e → FF F s s'' → (∀ q, q ≠ 68719483392 → s''.mem q = s'.mem q) → Q (nw v) s'') : wp (Nm.l_fe_rd_u64 C q) Q X s' := by
  subst e
  have R := h.rd hq
  have hz := h.z0; have hzn := h.zn
  have dz := T.le_z hz
  refine (fe_rd_u64_wp h.A h.P h.ok (show z < n by omega) (s := s') (by rw [R.bt (by omega)]; exact hz) dz).imp ?_ fun _ _ _ x => x
  rintro _ s2 ⟨a1, k, v, Y, rfl, a2, a3, a4, a5, a6, a7, a8⟩
  have kz : d + k ≤ z := by
    refine Nat.not_lt.mp fun c => ?_
    have hi : z - d < Y.length := by omega
    have e := a5 (z - d) hi
    rw [show d + (z - d) = z by omega, R.bt (by omega), hz] at e
    exact (int_ok a3 _ (List.getElem_mem hi)).1 (UInt8.toNat_inj.mp e.symm)
  refine hK s2 v Y (d + k) a3 a2 (T.bytes (a5.of (fun _ h => R.bt h) (by omega)) (int_ok a3) rfl a4) kz (by rw [a8]; exact upd1_self _ _ _) ⟨a1.trans hq.ffi, fun q hq' => ?_⟩ fun q hq' => by rw [a8, upd1_ne _ _ hq']
  rw [a8, upd1_ne _ _ fun c => hq' (by rw [c]; exact h.q)]; exact hq.same q hq'

/-- **A truth value after the text `l`.** -/
theorem bool_a (h : RcC C X F p n z s) (hq : FF F s s') (T : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hK : ∀ s'' (b : Bool) e, At (Bt s.mem p) (l ++ (if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101])) e → e ≤ z → s''.mem 68719483392 = p + nw e → FF F s s'' → (∀ q, q ≠ 68719483392 → s''.mem q = s'.mem q) → Q (if b then 1 else 0) s'') : wp (Nm.l_fe_rd_bool C q) Q X s' := by
  have hr := h.rd hq
  have hzn := h.zn
  have dz := T.le_z h.z0
  have hB := Bt_lt s.mem p
  have fin : ∀ x : W, FF F s (⟨upd1 s'.mem 68719483392 x, s'.clock, s'.ffi⟩ : St σ) := fun x => ⟨hq.ffi, fun q hq' => by
    show upd1 s'.mem 68719483392 x q = _
    rw [upd1_ne _ _ fun c => hq' (by rw [c]; exact h.q)]; exact hq.same q hq'⟩
  dsimp only [Nm.l_fe_rd_bool, Nm.s_fe_rd_bool]
  refine wp_ev (hr.b e (by omega)) (wp_ite (fun _ => ?_) fun _ => ?_)
  · lds e
    opn
    refine wp_ite (fun _ => by opn; exact bad_call h.A h.P _) fun c1 => ?_
    have T1 : At (Bt s.mem p) _ (d + 4) := T.lit (litk hB (hr.win (m := s.mem) (d := d) e 0 8 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c1)) [116, 114, 117, 101] (by decide) (by omega)
    refine wp_st64 (h.A _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    exact hK _ true (d + 4) T1 (T1.le_z h.z0) ((upd1_self s'.mem 68719483392 _).trans (adq e 4 4 rfl)) (fin _) fun q hq' => upd1_ne _ _ hq'
  · lds e
    opn
    refine wp_ite (fun _ => by opn; exact bad_call h.A h.P _) fun c1 => ?_
    have T1 : At (Bt s.mem p) _ (d + 5) := T.lit (litk hB (hr.win (m := s.mem) (d := d) e 0 8 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c1)) [102, 97, 108, 115, 101] (by decide) (by omega)
    refine wp_st64 (h.A _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    exact hK _ false (d + 5) T1 (T1.le_z h.z0) ((upd1_self s'.mem 68719483392 _).trans (adq e 5 5 rfl)) (fin _) fun q hq' => upd1_ne _ _ hq'

/-- Between two numbers of a list: `k` its index, `t` the text so far. -/
structure ArrI (C : Ctx) (F : W → Prop) (B : Nat → Nat) (o : W) (l : List UInt8) (s s' s1 : St σ) (U : List (List UInt8)) (us : List Nat) (t : List UInt8) (d : Nat) : Prop where
  ff : FF F s s1
  out : ∀ q, q ≠ 68719483392 → ¬ (o.toNat ≤ q.toNat ∧ q.toNat < o.toNat + 67108864) → s1.mem q = s'.mem q
  ints : Ints U us
  lt : ∀ u ∈ us, u < 1073741824
  len : us.length < 16777216
  args : ArgsAt C s1.mem o (us.map nw)
  at_ : At B (l ++ [91] ++ t) d

/-- **A list of indices after the text `l`**, stored at `o`. -/
theorem arr_a (h : RcC C X F p n z s) (hq : FF F s s') (T : At (Bt s.mem p) l d) (e : q = p + nw d) {o : W} (o8 : o.toNat % 8 = 0) (o1 : 68719483400 ≤ o.toNat) (o2 : o.toNat + 67108864 ≤ 335007449088) (oF : ∀ q : W, o.toNat ≤ q.toNat → q.toNat < o.toNat + 67108864 → F q)
    (hK : ∀ s'' U us e, Ints U us → (∀ u ∈ us, u < 1073741824) → us.length < 16777216 → At (Bt s.mem p) (l ++ (91 :: csv U ++ [93])) e → e ≤ z → s''.mem 68719483392 = p + nw e → FF F s s'' →
      (∀ q, q ≠ 68719483392 → ¬ (o.toNat ≤ q.toNat ∧ q.toNat < o.toNat + 67108864) → s''.mem q = s'.mem q) → ArgsAt C s''.mem o (us.map nw) → Q (nw us.length) s'') : wp (Nm.l_fe_rd_arr C q o) Q X s' := by
  have hA := h.A
  have hr := h.rd hq
  have hzn := h.zn
  have dz := T.le_z h.z0
  have hB := Bt_lt s.mem p
  have QF : F 68719483392 := h.q
  have h0 : ArgsAt C s'.mem o ([].map nw) := ⟨by omega, by simp only [List.map_nil, List.length_nil]; omega, fun j w hj => by simp at hj⟩
  have hl := h.ok.lt
  dsimp only [Nm.l_fe_rd_arr, Nm.s_fe_rd_arr]
  opn
  refine wp_ev (hr.b e (by omega)) (wp_ite (fun _ => by opn; exact bad_call h.A h.P _) fun c1 => ?_)
  have T1 : At (Bt s.mem p) _ (d + 1) := T.bytes (lit1 (c := 91) 91 rfl (Decidable.not_not.mp c1)) (by decide) rfl rfl
  have dz1 := T1.le_z h.z0
  have e1 := adq e 1 1 rfl
  refine wp_ev (hr.b e1 (by omega)) (wp_ite (fun c2 => ?_) fun _ => ?_)
  · have T2 : At (Bt s.mem p) _ (d + 2) := T1.bytes (lit1 (c := 93) 93 rfl c2) (by decide) rfl rfl
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    refine hK _ [] [] (d + 2) .nil (fun _ h => absurd h List.not_mem_nil) (by decide) (by rw [List.append_assoc] at T2; exact T2) (T2.le_z h.z0) ((upd1_self s'.mem 68719483392 _).trans (adq e1 1 1 rfl)) ⟨hq.ffi, fun q hq' => ?_⟩ (fun q h1 _ => upd1_ne _ _ h1) ?_
    · show upd1 s'.mem 68719483392 _ q = _
      rw [upd1_ne _ _ fun c => hq' (by rw [c]; exact QF)]; exact hq.same q hq'
    · exact ⟨by omega, by simp only [List.map_nil, List.length_nil]; omega, fun j w hj => by simp at hj⟩
  · opn
    refine wp_while (fun vs s1 => ∃ U us t d', vs = [nw us.length, p + nw d', o] ∧ t = preU U ∧ ArrI C F (Bt s.mem p) o l s s' s1 U us t d') ?_
      ⟨[], [], [], d + 1, by rw [e1]; rfl, rfl, hq, fun _ _ _ => rfl, .nil, fun _ h => absurd h List.not_mem_nil, by decide, h0, by rw [List.append_nil]; exact T1⟩
    rintro _ s1 ⟨U, us, _, d', rfl, rfl, J⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    nrm
    refine wp_call ((rd_a h (s' := s1.dec.dec) ⟨J.ff.ffi, J.ff.same⟩ J.at_ rfl ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro s2 u Y e2 IY vu T2 z2 q2 f2 g2
    refine wp_ev (glb hA s2.mem 68719483392 (by decide) (by decide) (by decide)) ?_
    rw [q2]
    refine wp_ite (fun _ => by opn; exact bad_call h.A h.P _) fun c3 => ?_
    have lu : u < 1073741824 := by rw [BitVec.le_def, nw64 (k := u) (by omega), show (1073741824 : W).toNat = 1073741824 from rfl] at c3; exact Nat.not_le.mp c3
    have lk := J.len
    have a2 : ArgsAt C s2.mem o (us.map nw) := argsAt_congr J.args fun a a4 b1 b2 => by
      have a8 := align8_toNat a
      exact ConPanqueque.Lift.Memo.ld32_congr a4 (g2 _ fun c => by rw [c, show (68719483392 : W).toNat = 68719483392 from rfl] at a8; omega)
    obtain ⟨m', hst, hargs, hout⟩ := Nd.snoc_st hA a2 (v := nw u) (by rw [nw_toNat (by omega)]; omega) (by omega) (by rw [List.length_map]; omega)
    have as := slot4_toNat (b := o) (n := us.length) (by omega) (Nat.le_refl _)
    have sm : ∀ q : W, ¬ (o.toNat ≤ q.toNat ∧ q.toNat < o.toNat + 67108864) → m' q = s2.mem q := fun q hq' => hout q fun c => hq' (by
      rw [List.length_map] at c; have := align8_toNat (slot4 o us.length); rw [c]; omega)
    refine wp_upd (by rw [slot4_shl]; rw [List.length_map] at hst; exact hst) ?_
    rw [show nw us.length + 1 = nw (us.length + 1) from by unfold nw; rw [BitVec.ofNat_add]; rfl]
    refine wp_ite (fun _ => wp_throw (h.cap _)) fun ck => ?_
    have ck : us.length + 1 < 16777216 := by rw [BitVec.le_def, nw_toNat (n := us.length + 1) (by omega), show (16777216 : W).toNat = 16777216 from rfl] at ck; exact Nat.not_le.mp ck
    have ln : (us ++ [u]).length = us.length + 1 := by rw [List.length_append]; rfl
    have f3 : FF F s (⟨m', s2.clock, s2.ffi⟩ : St σ) := ⟨f2.ffi, fun q hq' => (sm q fun c => hq' (oF q c.1 c.2)).trans (f2.same q hq')⟩
    have mk : ∀ t d, At (Bt s.mem p) (l ++ [91] ++ t) d → ArrI C F (Bt s.mem p) o l s s' (⟨m', s2.clock, s2.ffi⟩ : St σ) (U ++ [Y]) (us ++ [u]) t d := fun t d hh =>
      ⟨f3, fun q h1 h2 => (sm q h2).trans ((g2 q h1).trans (J.out q h1 h2)), ints_snoc IY J.ints, fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact J.lt x hx
        · rw [List.mem_singleton.mp hx]; exact lu, by rw [ln]; exact ck, by rw [List.map_append]; exact hargs, hh⟩
    rw [List.append_assoc, ← csv_snoc] at T2
    have hr2 := h.rd f3
    refine wp_ev (hr2.b rfl (by omega)) (wp_ite (fun c44 => ?_) fun _ => ?_)
    · have t44 := lit1 (c := 44) 44 rfl c44
      rw [← ln, show p + nw e2 + 1 = p + nw (e2 + 1) from nw_add p _ 1]
      refine wp_pure ⟨U ++ [Y], us ++ [u], _, e2 + 1, rfl, rfl, mk _ _ ?_⟩
      rw [preU_snoc, ← List.append_assoc]
      exact T2.bytes t44 (by decide) rfl rfl
    · opn
      refine wp_ite (fun c93 => wp_pure ?_) fun _ => wp_pure ?_
      · have T3 : At (Bt s.mem p) _ (e2 + 1) := T2.bytes (lit1 (c := 93) 93 rfl c93) (by decide) rfl rfl
        show wp _ _ _ _
        nrm
        refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
        have J3 := mk _ _ T2
        rw [← ln]
        refine hK _ (U ++ [Y]) (us ++ [u]) (e2 + 1) J3.ints J3.lt J3.len (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using T3) (T3.le_z h.z0) ((upd1_self m' 68719483392 _).trans (adq (rfl : p + nw e2 = p + nw e2) 1 1 rfl)) ⟨f3.ffi, fun q hq' => ?_⟩ (fun q h1 h2 => (upd1_ne _ _ h1).trans (J3.out q h1 h2)) ?_
        · show upd1 m' 68719483392 _ q = _
          rw [upd1_ne _ _ fun c => hq' (by rw [c]; exact QF)]; exact f3.same q hq'
        · refine argsAt_congr J3.args fun a a4 b1 b2 => ?_
          have a8 := align8_toNat a
          exact ConPanqueque.Lift.Memo.ld32_congr a4 (upd1_ne _ _ fun c => by rw [c, show (68719483392 : W).toNat = 68719483392 from rfl] at a8; omega)
      · show wp _ _ _ _
        nrm
        exact bad_call h.A h.P _

/-- The list is not touched by the later reads. -/
theorem args_q {m m' : W → W} {o : W} {l : List W} (h : ArgsAt C m o l) (o1 : 68719483400 ≤ o.toNat) (e : ∀ q, q ≠ 68719483392 → m' q = m q) : ArgsAt C m' o l :=
  argsAt_congr h fun a a4 b1 b2 => by
    have a8 := align8_toNat a
    exact ConPanqueque.Lift.Memo.ld32_congr a4 (e _ fun c => by rw [c, show (68719483392 : W).toNat = 68719483392 from rfl] at a8; omega)

/-- **What a declaration's line says**, when it has been read: the level parameters are at `FE_SCR2`. -/
structure DcL (C : Ctx) (F : W → Prop) (p : W) (s s' : St σ) (l : List UInt8) (cv : ConLeche.Frontend.CVRec) (d : ConLeche.Frontend.DeclRec) : Prop where
  ff : FF F s s'
  ln : LnAt s.mem p l (.decl d)
  args : ArgsAt C s'.mem 133143986176 (cv.levelParams.map nw)
  lt : ∀ u ∈ cv.levelParams, u < 1073741824
  len : cv.levelParams.length < 16777216
  hn : cv.name < 100000000000000
  ht : cv.type < 100000000000000
end

theorem Fd_decl {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d e f g i : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 100, 101, 99, 108]) [a, b, c, d, e, f, g, i] = Nm.l_fe_decl C a b c d e f g i := by unfold Fd; rw [Nm.F_fe_decl h]; rfl

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.rd_a
#print axioms ConPanqueque.Lift.Txt.bool_a
#print axioms ConPanqueque.Lift.Txt.arr_a
