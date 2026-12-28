import ConPanqueque.Lift.Trial.VdFn
import ConPanqueque.Lift.Trial.IbBl
import ConPanqueque.Lift.Trial.RkAdd

/-!
# Trial: the first reading of an inductive block

**`ind_decl1_wp`**: in the first phase `ind_decl` checks the block and notes its names and expressions.  **`indOk`**: so the reader of inductive blocks does what `rk_add` asks (`IndOk`).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend

section
variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop} {D : RdB} {s0 x y : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W}

/-- Only notes have been written. -/
structure Nn (x y : St σ) : Prop where
  ffi : y.ffi = x.ffi
  out : ∀ q, ¬ RcN q → y.mem q = x.mem q
  nb : (y.mem 68719478392).toNat ≤ 134217728

theorem Nn.dec (h : Nn x y) : Nn x y.dec := ⟨h.ffi, h.out, h.nb⟩

theorem Nn.name (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Nn x y) {c : W} {Q : W → St σ → Prop} (hK : ∀ y', Nn x y' → Q 0 y') : wp (Nm.l_rk_note_name C c) Q X y :=
  noteName_wp hA hX fun s' f o b => hK s' ⟨f.trans h.ffi, fun q hq => (o q hq).trans (h.out q hq), b⟩

theorem Nn.expr (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Nn x y) {c : W} {Q : W → St σ → Prop} (hK : ∀ y', Nn x y' → Q 0 y') : wp (Nm.l_rk_note_expr C c) Q X y :=
  noteExpr_wp hA hX fun s' f o b => hK s' ⟨f.trans h.ffi, fun q hq => (o q hq).trans (h.out q hq), by rw [b]; exact h.nb⟩

theorem Fd_ind_decl (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 100, 101, 99, 108]) [] = Nm.l_ind_decl C := by unfold Fd; rw [Nm.F_ind_decl hctx]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
/-- **`ind_decl` in the first phase.** -/
theorem ind_decl1_wp (K : IbK C X F p n z s Ex J Pw) (V : VdK C X F s Ex pi so rn) (h : IbI C F s Ex J D s0) (hr : D.rc = D.nrl) (ph : s0.mem 68719478344 = 1) (nb : (s0.mem 68719478392).toNat ≤ 134217728) {Q : W → St σ → Prop}
    (hQ : ∀ npd s1 kss x y, VdOk C s Ex D pi so rn npd s0.dec s1 kss x → Nn x y → Q 0 y) : wp (Nm.l_ind_decl C) Q X s0 := by
  have hA := K.rc.A
  have hX := K.rc.cap
  have l1 := h.ntl; have l2 := h.ncl; have l3 := h.nrl; have l4 := h.rll
  have rd : ∀ (T b : W) (g i N : Nat) (m : W → W), i < N → (T.toNat % 4 = 0 ∧ 2 ^ 30 ≤ T.toNat ∧ T.toNat + N * 2 ^ g < 335007449000 ∧ N * 2 ^ g < 2 ^ 40) → 2 ≤ g → b.toNat % 4 = 0 ∧ b.toNat < 60 → ∃ v, ld32 C m (T + nw i <<< g + b) = some v := fun T b g i N m hi hT hg hb => by
    have p4 : 2 ^ g = 4 * 2 ^ (g - 2) := by rw [show g = g - 2 + 2 by omega, Nat.pow_add]; simp; omega
    have le : i * 2 ^ g ≤ N * 2 ^ g := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
    have ig : i ≤ i * 2 ^ g := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)
    have e : (T + nw i <<< g + b).toNat = T.toNat + i * 2 ^ g + b.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw64 (by omega)]; omega
    have m4 : i * 2 ^ g % 4 = 0 := by rw [p4, ← Nat.mul_assoc, Nat.mul_comm i 4, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
    exact ld32_ex hA m (by omega) (by omega) (by omega)
  dsimp only [Nm.l_ind_decl, Nm.s_ind_decl]
  refine wp_retS (wp_seqS (wp_call ((ind_validate_wp K V (h.same K (s2 := s0.dec) rfl rfl) fun npd s1 kss x hv => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)))
  have vs := hv.vi.vs
  have ox : ∀ q : W, ¬ IdW q → x.mem q = s0.mem q := fun q hq => vs.out q fun c => hq c.id
  have ce : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776168 → x.mem q = s0.mem q := fun q q1 q2 => vs.out q fun c => by
    rcases c with c | c | c | c
    · rw [c] at q2; exact absurd q2 (by decide)
    · rw [c] at q2; exact absurd q2 (by decide)
    · omega
    · omega
  have nx : Nn x x := ⟨rfl, fun _ _ => rfl, by rw [ox _ (by unfold IdW; decide)]; exact nb⟩
  refine wp_pure ?_
  show wp _ _ _ _
  refine wp_ev (glb hA x.mem 292057776128 (by decide) (by decide) (by decide)) (wp_ev (glb hA x.mem 292057776136 (by decide) (by decide) (by decide)) (wp_ev (glb hA x.mem 292057776144 (by decide) (by decide) (by decide)) (wp_ev (glb hA x.mem 68719478344 (by decide) (by decide) (by decide)) ?_)))
  rw [ce 292057776128 (by decide) (by decide), ce 292057776136 (by decide) (by decide), ce 292057776144 (by decide) (by decide), h.nt, h.nc, h.nr, ox 68719478344 (by unfold IdW; decide), ph]
  refine wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun c => absurd rfl c))
  refine wp_popS (wp_seqS (wp_for (fun i vs y => vs = [nw i, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Nn x y) D.tys.length (by omega) (by rintro i _ y ⟨rfl, _⟩; rfl) ?_ ?_ ⟨rfl, nx⟩))
  · rintro i _ y hi ⟨rfl, v⟩
    obtain ⟨a, ea⟩ := rd 292058824704 0 6 i 16384 y.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_ev (by exact ea) (wp_seqS (wp_call ((v.dec.dec.name hA hX fun y1 v1 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)))
    obtain ⟨b, eb⟩ := rd 292058824704 4 6 i 16384 y1.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_pure (wp_ev (by exact eb) (wp_seqS (wp_call ((v1.dec.expr hA hX fun y2 v2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x))))
    exact wp_pure (wp_pure ⟨congrArg (fun q => [q, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v2⟩)
  rintro _ y ⟨rfl, v⟩
  refine wp_seqS (wp_for (fun i vs y => vs = [nw i, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Nn x y) D.cts.length (by omega) (by rintro i _ y ⟨rfl, _⟩; rfl) ?_ ?_ ⟨rfl, v⟩)
  · rintro i _ y hi ⟨rfl, v⟩
    obtain ⟨a, ea⟩ := rd 292066164736 0 6 i 65536 y.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_ev (by exact ea) (wp_seqS (wp_call ((v.dec.dec.name hA hX fun y1 v1 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)))
    obtain ⟨b, eb⟩ := rd 292066164736 4 6 i 65536 y1.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_pure (wp_ev (by exact eb) (wp_seqS (wp_call ((v1.dec.expr hA hX fun y2 v2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x))))
    exact wp_pure (wp_pure ⟨congrArg (fun q => [q, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v2⟩)
  clear v y
  rintro _ y ⟨rfl, v⟩
  refine wp_seqS (wp_for (fun i vs y => vs = [nw i, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Nn x y) D.rcs.length (by omega) (by rintro i _ y ⟨rfl, _⟩; rfl) ?_ ?_ ⟨rfl, v⟩)
  · rintro i _ y hi ⟨rfl, v⟩
    obtain ⟨a, ea⟩ := rd 292059873280 0 6 i 16384 y.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_ev (by exact ea) (wp_seqS (wp_call ((v.dec.dec.name hA hX fun y1 v1 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)))
    obtain ⟨b, eb⟩ := rd 292059873280 4 6 i 16384 y1.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_pure (wp_ev (by exact eb) (wp_seqS (wp_call ((v1.dec.expr hA hX fun y2 v2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x))))
    exact wp_pure (wp_pure ⟨congrArg (fun q => [q, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v2⟩)
  clear v y
  rintro _ y ⟨rfl, v⟩
  refine wp_seqS (wp_for (fun i vs y => vs = [nw i, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Nn x y) D.nrl (by omega) (by
      rintro i _ y ⟨rfl, v⟩
      show (ld64 C y.mem 292057776152).bind _ = _
      rw [glb hA y.mem 292057776152 (by decide) (by decide) (by decide), v.out _ (by unfold RcN; decide), ce _ (by decide) (by decide), h.rl, hr]; rfl) ?_ ?_ ⟨rfl, v⟩)
  · rintro i _ y hi ⟨rfl, v⟩
    obtain ⟨b, eb⟩ := rd 292074553344 8 4 i 1048576 y.mem (by omega) (by decide) (by decide) (by decide)
    refine wp_ev (by exact eb) (wp_seqS (wp_call ((v.dec.dec.expr hA hX fun y2 v2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)))
    exact wp_pure (wp_pure ⟨congrArg (fun q => [q, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v2⟩)
  clear v y
  rintro _ y ⟨rfl, v⟩
  exact wp_pure (hQ npd s1 kss x y hv v)
end
end ConPanqueque.Lift.Txt

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s' : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL x : Nat}

/-- **What a first reading leaves**, from the line, the notes, and con-leche's declaration. -/
theorem RdI.rfin (h : RdI R S l st p s slot B P nn ty I fs NE NL) (ex : s.mem 68719479176 = nw x) (x1 : x ≤ 33554416) {ln : List UInt8} {d : DeclRec} {D : Declaration} (hl : LnAt s.mem p ln (.decl d)) (hD : declOf st.lk d = .ok (.inl D)) (hn : Nt C x (dcEs d) s s') :
    RrP R S l st p (p + nw (ln.length + 1)) s' := by
  have t1 := h.txt.lo; have t2 := h.txt.hi
  have e0 : s'.mem 68719479176 = s.mem 68719479176 := hn.out _ fun c => absurd c.num (by decide)
  have h' := h.frm (s' := s') (by rw [hn.ffi]; exact .refl _) (fun q hq => hn.out q fun c => hq (.inl c)) fun j hj => hn.low j (by rwa [ex, nw64 (by omega)] at hj)
  obtain ⟨l', e, hT⟩ := h.txt.line hl
  have hlen : l.length = ln.length + 1 + l'.length := by rw [e, List.length_append, List.length_cons]; omega
  obtain ⟨g, hg, h2⟩ := h.ex.ex
  refine ⟨ln, l', d, D, x, slot, B, _, nn, ty, I, fs, NE, NL, e, rfl, lnAt_congr hl (by omega) fun q q1 q2 => hn.out q fun c => ?_, hD, hn.nb, e0.trans ex, hn.xnt, hn.cap, h', fun j hj => ?_⟩
  · have := c.num; omega
  · obtain ⟨a1, w, a2, a3⟩ := hn.prs j hj
    have a1 : (dcEs d)[j] < NE := by rwa [h.ex.cnt, nw64 (by have := h.ex.lim; omega)] at a1
    obtain ⟨w', b1, b2, b3⟩ := h2 _ a1
    obtain rfl : w = w' := Option.some.inj (a2.symm.trans b1)
    exact ⟨w, _, a3, hg.get? a1, Nd.den_mem (fun q q1 q2 => hn.out q fun c => by have := c.num; omega) b2⟩

/-- What the reader of a block is given, in the first phase. -/
theorem RdI.ibK (h : RdI R S l st p s slot B P nn ty I fs NE NL) (h0 : P1 s x) :
    IbK C X Rc1 p (l.length + 1024) l.length s (ExD C s.mem fs.atoms B st.expr) (fun es s' => Nt C x es s s') RcP := by
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  have t1 := h.txt.lo; have t2 := h.txt.hi
  have lim := h.ex.lim
  refine ⟨⟨R.hA, R.hP, R.hX, R.hD, r1, fun q hq c => ?_, r3, h.txt.z, .inl (.inl rfl)⟩, fun q c => .inl c, fun q c => .inr (.inr (.inr c)), h.nnm, fun q c => ?_, fun u w hu => ?_, fun q c => ⟨.inr (.inr (.inl c)), ?_, ?_⟩,
    fun es s1 s2 hj hf o => hj.move hf (fun q hq => o q fun c => hq (c.elim .inl fun c => .inr (.inr c))) (by rw [o _ (by unfold RcS IdW; decide)]; exact hj.nb), fun es s1 a Q hj _ ha hK => ?_⟩
  · have := c.num; unfold InR at hq; omega
  · have := c.num; omega
  · obtain ⟨c, rfl, -, c2, -⟩ := h.nmAt hu.lt hu.rd
    rw [nw64 (by omega)]; exact c2
  · intro d
    rcases c with c | c
    · rw [c] at d; revert d; unfold RcS; decide
    · rcases d with d | d
      · rw [d] at c; exact absurd c (by decide)
      · omega
  · intro d
    unfold IdW at d
    rcases c with c | c
    · rw [c] at d; revert d; decide
    · omega
  · refine Nt.exp R.hA R.hP R.hX h0 hj ha fun w s2 a1 a2 a3 a4 => ?_
    obtain ⟨g, hg, h2⟩ := h.ex.ex
    have a1 : a < NE := by rwa [h.ex.cnt, nw64 (by omega)] at a1
    obtain ⟨w', d1, b1, -⟩ := h2 _ a1
    obtain rfl : w = w' := Option.some.inj (a2.symm.trans d1)
    have b3 : st.expr a = .ok (g a) := by unfold StateD.expr; rw [hg.get? a1]; rfl
    obtain ⟨_, _, _, _, r, -⟩ := b1.view
    exact hK w s2 ⟨_, b1, b3⟩ r.hi a3 (a3.ffi.trans hj.ffi.symm) a4

/-- **The first reading of an inductive block.** -/
theorem indOk (hF : ∀ s, X (nm [69, 114, 114]) 14 s) : IndOk R := by
  rintro S l st p s ⟨slot, B, P, nn, ty, I, fs, NE, NL, h⟩ c1 c2 c3 c4
  obtain ⟨x, ex, x1⟩ := h.xn
  have lim := h.ex.lim
  have h0 : P1 s x := ⟨h.nnm, by rw [h.ex.cnt, nw64 (by omega)]; exact lim, c1, c3.trans ex, x1, c2, c4⟩
  have K := h.ibK h0
  obtain ⟨AN, e, hM⟩ := h.nms.mem
  have N : NmK C s.mem S.nn S.K AN e R.f st.name := ⟨hM.tab.rows, h.nms.good.now, h.nms.inj, fun u w hu => by
    obtain ⟨c, a, b, -, d⟩ := h.nmAt hu.lt hu.rd
    exact ⟨c, a, b, by rw [← h.name]; exact d⟩⟩
  have V := vdK_of (X := X) (F := Rc1) (A := fs.atoms) (B := B) (ex := st.expr) R.hA hF N fun q c => by
    have := c.num
    refine ⟨fun d => ?_, by omega⟩
    rcases d with d | d | d | d
    · omega
    · omega
    · have := ownN d; omega
    · omega
  refine r_ind_wp K (h0.nil rfl (fun _ _ => rfl) rfl) fun ln cts rcs tys nrl pc s2 hl hi => ?_
  rw [Fd_ind_decl R.hctx]
  have hi' := hi.same K (s2 := s2.dec) rfl rfl
  refine ind_decl1_wp K V hi' rfl ((hi.ff.same _ fun c => absurd c.num (by decide)).trans c2) hi.j.nb fun npd s1 kss y z hv hz => ?_
  have hD := hv.block (lv := st.level) (hi'.same K (s2 := s2.dec.dec) rfl rfl) (mnK_of N)
  refine h.rfin ex x1 hl hD ((hi.j.move (hv.vi.vs.ffi) (fun q hq => hv.vi.vs.out q fun c => hq (.inr (.inr c.id))) ?_).move hz.ffi (fun q hq => hz.out q fun c => hq (.inr (.inl c))) hz.nb)
  rw [hv.vi.vs.out _ fun c => absurd c.id (by unfold IdW; decide)]; exact hi.j.nb
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.indOk
