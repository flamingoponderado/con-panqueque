import ConPanqueque.Lift.Trial.IbInv

/-!
# Trial: the steps of the block's reader

**`numR_wp`**: a count.  **`arrR_wp`**: a list of indices goes into the pool.  **`mapR_wp`**: and becomes a list of ids.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop}
  {D : RdB} {s' s2 : St σ} {T : W} {k : Nat} {f : Nat → W} {E : Ext} {l : List UInt8} {d : Nat} {q : W} {Q : W → St σ → Prop}

/-- A number that is a natural number of the text. -/
theorem numA_wp (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hK : ∀ s'' v Y e, IntText Y v → v < 100000000000000 → At (Bt s.mem p) (l ++ Y) e → e ≤ z → s''.mem 68719483392 = p + nw e → Mid C F s Ex J D T k f E s'' → Q (nw v) s'') : wp (Nm.l_fe_rd_u64 C q) Q X s' :=
  rd_a K.rc h.ib.ff A e fun s2 v Y e a1 a2 a3 a4 a5 a6 a7 => hK s2 v Y e a1 a2 a3 a4 a5 (h.q K a6 (a6.ffi.trans h.ib.ff.ffi.symm) a7)

/-- **A count.** -/
theorem numR_wp (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hK : ∀ s'' v Y e, IntText Y v → v < 1073741824 → At (Bt s.mem p) (l ++ Y) e → e ≤ z → s''.mem 68719483392 = p + nw e → Mid C F s Ex J D T k f E s'' → Q (nw v) s'') : wp (Nm.l_ind_rd_num C q) Q X s' := by
  dsimp only [Nm.l_ind_rd_num, Nm.s_ind_rd_num]
  opn
  refine wp_call ((numA_wp (s' := s'.dec) K (h.same K rfl rfl) A e fun s2 v Y e a1 a2 a3 a4 a5 a6 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  refine wp_ite (fun _ => by opn; exact bad_call K.rc.A K.rc.P _) fun c => wp_pure ?_
  exact hK s2 v Y e a1 (by rw [BitVec.le_def, nw64 (k := v) (by omega), show (1073741824 : W).toNat = 1073741824 from rfl] at c; exact Nat.not_le.mp c) a3 a4 a5 a6

/-- **A truth value.** -/
theorem booR_wp (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hK : ∀ s'' (b : Bool) e, At (Bt s.mem p) (l ++ boolT b) e → e ≤ z → s''.mem 68719483392 = p + nw e → Mid C F s Ex J D T k f E s'' → Q (bW b) s'') : wp (Nm.l_fe_rd_bool C q) Q X s' :=
  bool_a K.rc h.ib.ff A e fun s2 b e a3 a4 a5 a6 a7 => hK s2 b e a3 a4 a5 (h.q K a6 (a6.ffi.trans h.ib.ff.ffi.symm) a7)

theorem even_up {x : Nat} (h : x < 2 ^ 40) : ((nw x + 1) &&& 18446744073709551614 : W) = nw ((x + 1) / 2 * 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (nw x + 1 : W).toNat = x + 1 := by rw [BitVec.toNat_add, nw64 (by omega), show (1 : W).toNat = 1 from rfl]; omega
  rw [msk_nat (nw x + 1) 1 63 (by decide), e, nw64 (by omega)]; omega

/-- **A list of indices into the pool.** -/
theorem arrR_wp (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hK : ∀ s'' U us e pc, Ints U us → (∀ u ∈ us, u < 1073741824) → us.length < 16777216 → At (Bt s.mem p) (l ++ (91 :: csv U ++ [93])) e → e ≤ z → s''.mem 68719483392 = p + nw e → s''.mem 132070244352 = nw us.length → D.pc + us.length ≤ pc →
      Mid C F s Ex J { D with pl := D.pc, pc := pc } T k f E s'' → ArgsAt C s''.mem (plA D.pc) (us.map nw) → Q (nw D.pc) s'') : wp (Nm.l_ind_rd_arr C q) Q X s' := by
  have hA := K.rc.A
  have hp := h.ib.pcl; have hl := h.ib.pll; have he := h.ib.pe
  have pn := plA_nat (k := D.pc) (by omega)
  dsimp only [Nm.l_ind_rd_arr, Nm.s_ind_rd_arr]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.ib.pc]
  opn
  refine wp_call ((arr_a (s' := s'.dec) (o := plA D.pc) K.rc ⟨h.ib.ff.ffi, h.ib.ff.same⟩ A e (by omega) (by omega) (by omega) (fun q q1 q2 => K.hI q (by unfold IdW; omega)) fun s2 U us e a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have a8 : ∀ q : W, q ≠ 68719483392 → ¬ ((plA D.pc).toNat ≤ q.toNat ∧ q.toNat < (plA D.pc).toNat + 67108864) → s2.mem q = s'.mem q := a8
  opn
  refine wp_ite (fun _ => wp_throw (K.rc.cap _)) fun c => ?_
  have sm : (nw D.pc + nw us.length : W) = nw (D.pc + us.length) := by unfold nw; rw [BitVec.ofNat_add]
  rw [sm] at c ⊢
  have c : D.pc + us.length < 134217728 := by rw [BitVec.le_def, nw64 (by omega), show (134217728 : W).toNat = 134217728 from rfl] at c; exact Nat.not_le.mp c
  rw [even_up (by omega)]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
  suffices H : ∀ s3 : St σ, s3.ffi = s2.ffi → s3.mem = upd1 (upd1 s2.mem 292057776160 (nw ((D.pc + us.length + 1) / 2 * 2))) 132070244352 (nw us.length) → Q (nw D.pc) s3 from H _ rfl rfl
  intro s3 f3 m3
  have k1 : (292057776160 : W).toNat = 292057776160 := rfl
  have k2 : (132070244352 : W).toNat = 132070244352 := rfl
  have k3 : (68719483392 : W).toNat = 68719483392 := rfl
  have w3 : ∀ q : W, q.toNat ≠ 292057776160 → q.toNat ≠ 132070244352 → s3.mem q = s2.mem q := fun q q1 q2 => by rw [m3, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  have ff : FF F s s3 := ⟨f3.trans a7.ffi, fun q hq => (w3 q (fun c => hq (K.hI q (by unfold IdW; omega))) fun c => hq (K.hS q (.inr ⟨by omega, by omega⟩))).trans (a7.same q hq)⟩
  have j : J D.es s3 := K.move _ s' _ h.ib.j (f3.trans (a7.ffi.trans h.ib.ff.ffi.symm)) fun q hq => by
    have h1 : q ≠ 68719483392 := fun c => hq (.inl (.inl c))
    have h2 : ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) := fun c => hq (.inl (.inr c))
    have h3 : ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) := fun c => hq (.inr c)
    rw [w3 q (by omega) (by omega)]; exact a8 q h1 (by omega)
  have out : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292326211584 + 4 * D.pc → q.toNat ≠ 292057776160 → s3.mem q = s'.mem q := fun q q1 q2 q3 => (w3 q q3 (by omega)).trans (a8 q (ne_of_toNat (by omega)) (by omega))
  refine hK s3 U us e ((D.pc + us.length + 1) / 2 * 2) a1 a2 a3 a4 a5 (by rw [w3 _ (by decide) (by decide)]; exact a6) (by rw [m3, upd1_self]) (by omega)
    (h.keepG ff j (fun q q1 q2 => out q q1 (by omega) (by omega)) (by rw [m3, upd1_ne _ _ (by decide), upd1_self]) hl (by omega) (by omega) (by omega) fun q q1 q2 => out q (by omega) (by omega) (by omega)) ?_
  refine argsAt_congr a9 fun b b4 b1 b2 => ConPanqueque.Lift.Memo.ld32_congr b4 ?_
  have := align8_toNat b
  exact w3 _ (by omega) (by omega)

/-- **The list's names.** -/
theorem mapR_wp (K : IbK C X F p n z s Ex J Pw) {pc : Nat} (h : Mid C F s Ex J { D with pl := D.pc, pc := pc } T k f E s') {us : List Nat} (hu : ∀ u ∈ us, u < 1073741824) (hn : us.length < 16777216) (hp : D.pc + us.length ≤ pc) (he : D.pc % 2 = 0)
    (ha : ArgsAt C s'.mem (plA D.pc) (us.map nw)) (hK : ∀ w s'', s''.mem 68719483392 = s'.mem 68719483392 → Mid C F s Ex J { D with pl := pc, pc := pc } T k f { E with ls := (D.pc, us) :: E.ls } s'' → Q w s'') : wp (Nm.l_fe_map_names C (plA D.pc) (nw us.length)) Q X s' := by
  have hA := K.rc.A
  have pcl : pc ≤ 134217728 := h.ib.pcl
  have pn := plA_nat (k := D.pc) (by omega)
  obtain ⟨n1, n2⟩ := K.nmr h.ib.ff
  have nn := K.nn
  refine nmMapAt_wp (o := plA D.pc) (by omega) (by omega) (by omega) hA K.rc.P hn hu ha (by rw [n1]; exact nn) fun s2 ws b1 b2 b3 b4 b5 => ?_
  rw [n1] at b2
  have T1 : TabL C s.mem 114890375168 us ws := b1.of fun u hu => (n2 u (by have := b2 u hu; omega)).symm
  have ff : FF F s s2 := ⟨b4.trans h.ib.ff.ffi, fun q hq => (b5 q fun c => hq (K.hI q (by unfold IdW; omega))).trans (h.ib.ff.same q hq)⟩
  have j : J D.es s2 := K.move _ s' _ h.ib.j b4 fun q hq => b5 q fun c => hq (.inr (by unfold IdW; omega))
  have k1 : (292057776160 : W).toNat = 292057776160 := rfl
  have out : ∀ q : W, q.toNat < 292326211584 + 4 * D.pc → s2.mem q = s'.mem q := fun q q1 => b5 q (by omega)
  have M := h.keepG (es := D.es) (pl := pc) (pc := pc) ff j (fun q q1 q2 => out q (by omega)) ((out _ (by omega)).trans h.ib.pc) h.ib.pll (Nat.le_refl _) pcl h.ib.pe fun q q1 q2 => out q q2
  refine hK _ s2 (b5 _ (by have : (68719483392 : W).toNat = 68719483392 := rfl; omega)) { M with ls := fun x hx => ?_ }
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hp, hn, ⟨ws, T1, b3⟩, b2⟩
  · exact M.ls x hx
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.numR_wp
#print axioms ConPanqueque.Lift.Txt.booR_wp
#print axioms ConPanqueque.Lift.Txt.arrR_wp
#print axioms ConPanqueque.Lift.Txt.mapR_wp
