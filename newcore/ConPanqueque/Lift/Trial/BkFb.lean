import ConPanqueque.Lift.Trial.BkFa

/-!
# Trial: the loops of `nest_frame`

`Kx.frKeys`: the key checks.  `Kx.frImgs`: the images of the parameters.  `Kx.frRecs`: the hole records and the holes.
`Kx.frCont`: the containers.  `Kx.frDescs`: the rows of the constructors.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

/-- **`xalloc`**, with a wide bound. -/
theorem xalloc_wide (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 62) :
    wp (Nm.l_xalloc C (nw n)) (x.Ret NoW fun w _ y => w.toNat = x.top ∧ x.top + n ≤ y.top ∧ y.P = x.P) X s := by
  have hl := x.tl; have hh := x.th; have h8 := x.t8
  have n64 : ∀ {m : Nat}, m < 2 ^ 64 → (nw m).toNat = m := fun h => by unfold nw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have e1 : ((nw x.top + nw n + 7 : W) &&& 0xFFFFFFFFFFFFFFF8).toNat = (x.top + n + 7) / 8 * 8 := by
    rw [show ((nw x.top + nw n + 7 : W) &&& 0xFFFFFFFFFFFFFFF8) = align8 (nw x.top + nw n + 7) from Nf.mask8 _, align8_toNat, BitVec.toNat_add, BitVec.toNat_add, n64 (by omega), n64 (by omega), show (7 : W).toNat = 7 from rfl]; omega
  dsimp only [Nm.l_xalloc, Nm.s_xalloc]
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_
  rw [x.topE]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_
  have hc : (x.top + n + 7) / 8 * 8 ≤ 287762808832 := by
    refine Nat.le_of_not_lt fun q => hc (BitVec.lt_def.2 ?_)
    rw [e1]; exact q
  refine wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_pure ?_)
  obtain ⟨y, y1, y2, y3⟩ := x.setTop (t := (x.top + n + 7) / 8 * 8) (by omega) (by omega) hc
  have e2 : ((nw x.top + nw n + 7 : W) &&& 0xFFFFFFFFFFFFFFF8) = nw ((x.top + n + 7) / 8 * 8) := BitVec.eq_of_toNat_eq (by rw [e1, n64 (by omega)])
  rw [e2]
  exact ⟨y, y3 (by omega) _ _, n64 (by omega), by omega, y2⟩

/-- Room for `n + 1` rows of 16 bytes, `n` the sum of the counts. -/
theorem Kx.room16L (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 57) : wp (Nm.l_xalloc C ((nw n + 1) <<< (4 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ x.top + 16 * (n + 1) ≤ y.top) X s := by
  have e : (nw n + 1) <<< (4 : Nat) = nw (16 * (n + 1)) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  exact (xalloc_wide x (n := 16 * (n + 1)) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, y3⟩) fun _ _ _ q => q

theorem row_nat {p : W} {n : Nat} (h : n < 2 ^ 30) (hp : p.toNat < 2 ^ 40) : (p + nw n <<< (4 : Nat) : W).toNat = p.toNat + 16 * n := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega

theorem nw_add1 (i : Nat) : nw i + 1 = nw (i + 1) := by rw [← nwA]; rfl

theorem Kx.Nma.ld {x : Kx V G g0 s} {p : W} {ns : List Name} (h : x.Nma p ns) {j : Nat} (hj : j < ns.length) : ∃ w, ld32 C s.mem (p + nw j <<< (2 : Nat)) = some w ∧ x.Nm w ns[j] := h.2 j hj

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The key checks.** -/
theorem Kx.frKeys (x : Kx V G g0 s) (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} (hW : x.Wx ctx q T) (hf : FndX G.env ctx.find?) {us : List Level} {ds : List Expr} {names : List Name} {ff pp pn hi uw dw npc gn gt : W} {r : List W}
    (hu : x.Lz uw us) (hd : x.Ts dw ds) (hl : ds.length < 2 ^ 32) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hg : x.Nma gn names) (hgl : names.length < 2 ^ 32) {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top QsW y → (∀ c ∈ names, ∃ cv caps, G.env.find? c = some (.indInfo cv caps)) → (∀ m, y.P m → x.P m ∧ ∀ c ∈ names, KcR G.env m.M q T ctx.find? c us ds) →
      Q (SR.norm (nw names.length :: ff :: pp :: pn :: hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: nw names.length :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 11 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 9 0 + x.getD 0 0 <<< (2 : Nat))) fun v => ((Fd C Nm.prog (nm [105, 110, 100, 95, 102, 97, 109, 105, 108, 121, 95, 107, 101, 121, 95, 99, 104, 101, 99, 107]) [v, x.getD 5 0, x.getD 6 0, x.getD 7 0]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))
      (0 :: ff :: pp :: pn :: hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: nw names.length :: r)) Q X s := by
  refine wp_count (a := 0) (b := 11) (n := names.length) hgl (fun i vs s5 => i ≤ names.length ∧ ∃ y : Kx V G g0 s5, vs = nw i :: ff :: pp :: pn :: hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: nw names.length :: r ∧
      x.Le x.top QsW y ∧ (∀ c ∈ names.take i, ∃ cv caps, G.env.find? c = some (.indInfo cv caps)) ∧ ∀ m, y.P m → x.P m ∧ ∀ c ∈ names.take i, KcR G.env m.M q T ctx.find? c us ds)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, fun _ h => (nomatch h), fun m hm => ⟨hm, fun _ h => (nomatch h)⟩⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2, y3⟩
    obtain ⟨v, v1, v2⟩ := (y1.nma hg (Nat.le_refl _)).ld hi'
    refine wp_ev v1 (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog _ [v, uw, dw, nw ds.length]) _ _) _ _ _
    rw [Fd_ind_family_key_check G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    have y1d : x.Le x.top QsW y.dec.dec := y1.trans yd.no y1.top
    have wd := hW.move (t := 0) (y1d.mono (Nat.le_refl _) fun _ q => WkZ.qs q) (Nat.le_refl _)
    obtain ⟨p, Lp, qb, -⟩ := wd.qb
    refine wp_call ((y.dec.dec.keyCheck Y wd.wc qb hf (yd.nm v2) (y1d.lz hu) (y1d.ts hd (Nat.le_refl _)) hl hdc).imp
      (fun _ s6 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_pure (wp_pure ⟨hi', u, by show (nw i + 1) :: _ = _; rw [nw_add1], (y1d.trans u1 y1d.top), ?_, fun m hm => ?_⟩)
    · intro c hc
      rw [List.take_succ_eq_append_getElem hi', List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact y2 c hc
      · exact u2
    · obtain ⟨n1, n2⟩ := u3 m hm
      obtain ⟨n3, n4⟩ := y3 m (yd.p m n1)
      refine ⟨n3, fun c hc => ?_⟩
      rw [List.take_succ_eq_append_getElem hi', List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact n4 c hc
      · exact n2
  rintro vs s5 ⟨-, y, rfl, y1, y2, y3⟩
  rw [List.take_length] at y2 y3
  exact hQ _ y y1 y2 y3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The images of the parameters.** -/
theorem Kx.frImgs {x : Kx V G g0 s0} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {np k : Nat} {f : Nat → Option Expr} {pp dw ar : W} {pn : Nat} {ds : List Expr} (hM : x.Him np k pp pn f) (hd : x.Ts dw ds) (hl : ds.length < 2 ^ 32) (hb : z.Buf ar (ds.length + 1)) (hm : x.top ≤ ar.toNat)
    {ho top ff hi uw npc gn gt gl : W} {r : List W}
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → z.top ≤ y.top → y.Ts ar (ds.map (·.replaceFVars f)) →
      Q (SR.norm (nw ds.length :: ar :: ho :: top :: ff :: pp :: nw pn :: hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: gl :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 10 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 9 0 + x.getD 0 0 <<< (2 : Nat))) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [y, x.getD 5 0, x.getD 6 0]).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) PM.throw)
      (0 :: ar :: ho :: top :: ff :: pp :: nw pn :: hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: gl :: r)) Q X s := by
  have hb3 := hb.2.2
  have hb2 := hb.2.1
  have hzh := z.th
  have x8 := x.t8
  refine wp_count (a := 0) (b := 10) (n := ds.length) hl (fun k vs s5 => k ≤ ds.length ∧ ∃ y : Kx V G g0 s5, vs = nw k :: ar :: ho :: top :: ff :: pp :: nw pn :: hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: gl :: r ∧
      x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.Fil ar (ds.length + 1) (fun j => j < k) (fun j => (ds.getD j (.sort .zero)).replaceFVars f))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, xz, Nat.le_refl _, .start hb fun j _ => Nat.not_lt_zero j⟩
  · rintro k vs s5 hk ⟨-, y, rfl, y1, y2, y3⟩
    obtain ⟨v, v1, v2⟩ := (y1.ts hd (Nat.le_refl _)).ld hk
    refine wp_ev v1 ?_
    show wp (PM.call (Fd C Nm.prog _ [v, pp, nw pn]) _ _) _ _ _
    rw [Fd_nest_img G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call ((y.dec.dec.himg (yd.den v2) ((y1.trans yd y1.top).him (fun _ q => q.elim) hM (Nat.le_refl _))).imp (fun w s6 ⟨u, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have yu : y.Le y.top NoW u := yd.trans u1 (Nat.le_refl _)
    have g : ds[k] = ds.getD k (.sort .zero) := getDE hk
    obtain ⟨m1, k1, -, a, k3, k4, k5⟩ := (y3.move yu (Nat.le_refl _)).put (j := k) (by omega) (show u.D w ((ds.getD k (.sort .zero)).replaceFVars f) by rw [← g]; exact u2) (Z := NoW)
    refine wp_upd k1 (wp_pure ⟨hk, a, by show (nw k + 1) :: _ = _; rw [nw_add1], (y1.trans yu y1.top).trans (k3.mono (by omega) fun _ q => q) (Nat.le_refl _), by have := yu.top; omega, k5.re fun j _ hj => ⟨?_, rfl⟩⟩)
    show j < k ∨ j = k
    omega
  rintro vs s5 ⟨-, y, rfl, y1, y2, y3⟩
  exact hQ _ y y1 y2 (y3.ts (by rw [List.length_map]; omega) (fun j hj => by rwa [List.length_map] at hj) fun j hj => by
    rw [List.length_map] at hj
    rw [List.getElem_map, getDE (d := .sort .zero) hj])

/-- What the containers say. -/
def GcR (ctx : NestCtx) (env : Env) (npc : W) (c : Name) : Prop := ∃ (np : Nat) (cs : List (ConstantVal × Nat)), nestContainer ctx c = some (np, cs) ∧ cs.length < 2 ^ 28 ∧ (cs ≠ [] → nw np = npc) ∧ np < 2 ^ 32 ∧ (∃ cv caps, env.find? c = some (.indInfo cv caps)) ∧ ArOk env c

/-- The constructors of a container. -/
def csOf (ctx : NestCtx) (c : Name) : List (ConstantVal × Nat) := ((nestContainer ctx c).getD (0, [])).2

theorem GcR.cs {ctx : NestCtx} {env : Env} {npc : W} {c : Name} (h : GcR ctx env npc c) : (csOf ctx c).length < 2 ^ 28 := by
  obtain ⟨np, cs, h1, h2, -⟩ := h
  unfold csOf; rw [h1]; exact h2

theorem flatC_snoc {ctx : NestCtx} {names : List Name} {i : Nat} (hi : i < names.length) : (names.take (i + 1)).flatMap (csOf ctx) = (names.take i).flatMap (csOf ctx) ++ csOf ctx names[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]; simp

theorem flatC_len {ctx : NestCtx} {env : Env} {npc : W} : ∀ {l : List Name}, (∀ c ∈ l, GcR ctx env npc c) → (l.flatMap (csOf ctx)).length ≤ l.length * 2 ^ 28
  | [], _ => Nat.le_refl _
  | c :: l, h => by
    have h1 := (h c List.mem_cons_self).cs
    have h2 := flatC_len fun c' h' => h c' (List.mem_cons_of_mem _ h')
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The containers.** -/
theorem Kx.frCont (x : Kx V G g0 s) {ctx : NestCtx} (hf : FndX G.env ctx.find?) {names : List Name} {gn npc : W} (hg : x.Nma gn names) (hgl : names.length < 2 ^ 26) {pt ho top ff pp pn hi uw dw nds gt : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → (∀ c ∈ names, GcR ctx G.env npc c) →
      Q (SR.norm (nw names.length :: nw (names.flatMap (csOf ctx)).length :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 15 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 13 0 + x.getD 0 0 <<< (2 : Nat))) fun y => (Nm.l_nest_container C y).call (fun w => if w = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.ev (fun s => ld64 C s.mem 68719478584) fun v => PM.popS List.tail ((if v ≠ 0 then PM.ev (fun s => ld64 C s.mem 68719478576) fun y => if y ≠ x.getD 12 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (w :: x)) else PM.pure (SR.norm (w :: x))).seqS fun x => PM.ev (fun s => ld64 C s.mem 68719478584) fun v => PM.pure (SR.norm ((x.set 2 (x.getD 2 0 + v)).set 1 (x.getD 1 0 + 1))))) PM.throw)
      (0 :: 0 :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r)) Q X s := by
  refine wp_count (a := 0) (b := 15) (n := names.length) (by omega) (fun i vs s5 => i ≤ names.length ∧ ∃ y : Kx V G g0 s5, vs = nw i :: nw ((names.take i).flatMap (csOf ctx)).length :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r ∧
      x.Le x.top NoW y ∧ ∀ c ∈ names.take i, GcR ctx G.env npc c)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, fun _ h => (nomatch h)⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2⟩
    obtain ⟨v, v1, v2⟩ := (y1.nma hg (Nat.le_refl _)).ld hi'
    refine wp_ev v1 ?_
    show wp (PM.call (Nm.l_nest_container C v) _ _) _ _ _
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call ((y.dec.dec.container hf (yd.nm v2)).imp (fun w s6 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
    have yu : y.Le y.top NoW u := yd.trans (u1 _) (Nat.le_refl _)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
    obtain ⟨-, np, cs, c1, c2, c3, c4, c5, c6, c7⟩ := u3.resolve_left w0
    have r1 : ld64 C s6.mem 68719478584 = some (nw cs.length) := (ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some c5)
    have r0 : ld64 C s6.mem 68719478576 = some (nw np) := (ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some c4)
    have ce : csOf ctx names[i] = cs := by unfold csOf; rw [c1]; rfl
    have go : (cs ≠ [] → nw np = npc) → loopQ (fun vs s5 => i + 1 ≤ names.length ∧ ∃ y : Kx V G g0 s5, vs = nw (i + 1) :: nw ((names.take (i + 1)).flatMap (csOf ctx)).length :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r ∧
        x.Le x.top NoW y ∧ ∀ c ∈ names.take (i + 1), GcR ctx G.env npc c) Q (SR.norm ((nw i + 1) :: (nw ((names.take i).flatMap (csOf ctx)).length + nw cs.length) :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r)) s6 := fun hn =>
      ⟨hi', u, by rw [nw_add1, nwA, flatC_snoc hi', List.length_append, ce], y1.trans yu y1.top, fun c hc => by
        rw [List.take_succ_eq_append_getElem hi', List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact y2 c hc
        · exact ⟨np, cs, c1, c3, hn, c2, c6, c7⟩⟩
    refine wp_ev r1 (wp_popS (wp_seqS (wp_ite (fun h0 => ?_) fun h0 => ?_)))
    · refine wp_ev r0 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun h1 => wp_pure (wp_ev r1 (wp_pure (go fun _ => Classical.byContradiction h1))))
    · refine wp_pure (wp_ev r1 (wp_pure (go fun h => absurd (Classical.byContradiction h0) fun e => h (List.eq_nil_of_length_eq_zero (nwInj (b := 0) (by omega) (by decide) e)))))
  rintro vs s5 ⟨-, y, rfl, y1, y2⟩
  rw [List.take_length] at y2 ⊢
  exact hQ _ y y1 y2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The rows of the constructors.** -/
theorem Kx.frDescs {x : Kx V G g0 s0} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {ctx : NestCtx} (hf : FndX G.env ctx.find?) {names : List Name} {gn npc cd : W} (hg : x.Nma gn names) (hgl : names.length < 2 ^ 26) (hc : ∀ c ∈ names, GcR ctx G.env npc c)
    (h8 : cd.toNat % 8 = 0) (h1 : 283467841536 ≤ cd.toNat) (hm : x.top ≤ cd.toNat) (hb : cd.toNat + 16 * (names.flatMap (csOf ctx)).length ≤ z.top) {tot pt ho top ff pp pn hi uw dw nds gt : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → z.top ≤ y.top → y.Dsc cd (names.flatMap (csOf ctx)) →
      Q (SR.norm (nw (names.flatMap (csOf ctx)).length :: nw names.length :: cd :: tot :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 1 0 < x1.getD 17 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 15 0 + x.getD 1 0 <<< (2 : Nat))) fun y => (Nm.l_nest_ctor_descs C y (x.getD 2 0 + x.getD 0 0 <<< (4 : Nat))).call (fun w => PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + w)).set 1 (x.getD 1 0 + 1)))) PM.throw)
      (0 :: 0 :: cd :: tot :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r)) Q X s := by
  have hzh := z.th
  refine wp_count (a := 1) (b := 17) (n := names.length) (by omega) (fun i vs s5 => i ≤ names.length ∧ ∃ y : Kx V G g0 s5, vs = nw ((names.take i).flatMap (csOf ctx)).length :: nw i :: cd :: tot :: pt :: ho :: top :: ff :: pp :: pn :: hi :: uw :: dw :: nds :: npc :: gn :: gt :: nw names.length :: r ∧
      x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.Dsc cd ((names.take i).flatMap (csOf ctx)))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, xz, Nat.le_refl _, fun _ _ h => (nomatch h)⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2, y3⟩
    obtain ⟨v, v1, v2⟩ := (y1.nma hg (Nat.le_refl _)).ld hi'
    obtain ⟨np, cs, c1, c2, -, -, c6, c7⟩ := hc _ (List.getElem_mem hi')
    have ce : csOf ctx names[i] = cs := by unfold csOf; rw [c1]; rfl
    have hs := flatC_snoc (ctx := ctx) hi'
    rw [ce] at hs
    have hlen : ((names.take i).flatMap (csOf ctx)).length + cs.length ≤ (names.flatMap (csOf ctx)).length := by
      have : (names.flatMap (csOf ctx)) = (names.take (i + 1)).flatMap (csOf ctx) ++ (names.drop (i + 1)).flatMap (csOf ctx) := by rw [← List.flatMap_append, List.take_append_drop]
      rw [this, hs, List.length_append, List.length_append]; omega
    obtain ⟨L0, hL0⟩ : ∃ L0, L0 = (names.take i).flatMap (csOf ctx) := ⟨_, rfl⟩
    rw [← hL0] at hs hlen y3
    have ep : (cd + nw L0.length <<< (4 : Nat) : W).toNat = cd.toNat + 16 * L0.length := row_nat (by omega) (by omega)
    refine wp_ev v1 ?_
    rw [← hL0]
    show wp (PM.call (Nm.l_nest_ctor_descs C v (cd + nw L0.length <<< (4 : Nat))) _ _) _ _ _
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call ((y.dec.dec.ctorDescs hf (yd.nm v2) c1 c6 c7 (p := cd + nw L0.length <<< (4 : Nat)) (by omega) (by omega) (by rw [ep]; show _ ≤ y.top; omega)).imp (fun w s6 ⟨hw, u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
    subst hw
    have u2 : u.top = y.top := u2
    refine wp_pure ⟨hi', u, ?_, ?_, by omega, ?_⟩
    · show (nw L0.length + nw cs.length) :: (nw i + 1) :: _ = _
      rw [nw_add1, nwA, hs, List.length_append]
    · exact (y1.trans yd y1.top).trans (u1.mono (by omega) fun _ q => q) (Nat.le_refl _)
    · rw [hs]
      refine Kx.Dsc.app (Kx.Dsc.keep (k := 0) (Z := NoW) ((yd.mono (Nat.zero_le _) fun _ q => q).trans (u1.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)) y3 (by omega) (by omega) (by omega) fun a a4 a1 a2 => ?_) u3
      have := align8_toNat a
      exact ld32_congr a4 (u1.ar _ (by unfold Arn; omega) (by omega))
  rintro vs s5 ⟨-, y, rfl, y1, y2, y3⟩
  rw [List.take_length] at y3 ⊢
  exact hQ _ y y1 y2 y3
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.frKeys
#print axioms ConPanqueque.Lift.Front.Kx.frImgs
#print axioms ConPanqueque.Lift.Front.Kx.frCont
#print axioms ConPanqueque.Lift.Front.Kx.frDescs
