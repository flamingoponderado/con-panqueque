import ConPanqueque.Lift.Trial.BkHd

/-!
# Trial: the arrays of the phase, and the formers at their telescopes

**`Kx.noBool`**: no member has the name of a constructor of `Bool`.  **`Kx.mparInit`**: the array of the openings.  **`Kx.cvInit`**: the
column of the formers' types.  **`Kx.Phs.reduceAll`**: `reduceMembers`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem reduceMembers_map {ops : CheckerOps CheckM} {env : Env} {nP : Nat} {f g : Nat → MemberShape} : ∀ {l : List Nat}, (∀ j ∈ l, reduceMember ops env (f j) nP = .ok (g j)) → reduceMembers ops env nP (l.map f) = .ok (l.map g)
  | [], _ => rfl
  | j :: l, h => by
    have h1 := h j List.mem_cons_self
    have h2 := reduceMembers_map (ops := ops) (env := env) (nP := nP) (f := f) (g := g) (l := l) fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, reduceMembers, h1, h2, bind, Except.bind, pure, Except.pure]

theorem posW_none {o : Option Nat} (ho : ∀ j, o = some j → j < 2 ^ 31) (h : posW o = 0) : o = none := by
  cases o with
  | none => rfl
  | some j => exact absurd h (posW_ne0 (ho j rfl))

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

/-- **One name of `Bool`.** -/
theorem Kx.memNot (x : Kx V G g0 s) {names : List Name} (hm : x.Mem names) (hl : names.length < 2 ^ 31) (hw : x.Wc) {a : W} {n : Name} (ha : (a, n) ∈ pinCells) {κ : W → W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ v w s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → (w = 0 → n ∉ names) → wp (κ v w) Q X s2) : wp (PM.ev (fun s => ld64 C s.mem a) fun v => (Nm.l_ind_member C v).call (κ v) PM.throw) Q X s := by
  obtain ⟨i, i1, i2, i3⟩ := hw a n ha
  have hbd := x.Q.inv.nam.bd
  have hn : x.Nm (nw i) n := ⟨i, rfl, by omega, i3⟩
  refine wp_ev i2 (x.callR (x.dec.mem ((x.le_dec (k := 0) (Z := NoW)).mem hm fun _ q => q.elim) ((x.le_dec (k := 0) (Z := NoW)).nm hn)) fun w s1 y y1 yt ym hw => hk _ w s1 y (fun k => y1 k NoW) yt fun w0 => ?_)
  rw [hw] at w0
  have := posW_none (fun j hj => by have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; omega) w0
  intro hin
  exact absurd (List.findIdx?_eq_none_iff.1 this n hin) (by simp)

/-- **No member at a name of a constructor of `Bool`.** -/
theorem Kx.noBool (x : Kx V G g0 s) {names : List Name} (hm : x.Mem names) (hl : names.length < 2 ^ 31) (hw : x.Wc) {L : List W} :
    wp (PM.ev (fun s => ld64 C s.mem 68719477384) fun v => (Nm.l_ind_member C v).call (fun w => if w = 0 then PM.ev (fun s => ld64 C s.mem 68719477392) fun v =>
        PM.popS List.tail (((Nm.l_ind_member C v).call (fun w => PM.pure (SR.norm (w :: L))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.throw (nm [69, 114, 114]) 18)
      else PM.throw (nm [69, 114, 114]) 18) PM.throw)
      (fun r s' => r = .norm L ∧ boolTrueName ∉ names ∧ boolFalseName ∉ names ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  refine x.memNot hm hl hw (n := boolTrueName) (by simp [pinCells]) (κ := fun _ w => if w = 0 then _ else _) fun _ w s1 y y1 y2 y3 => wp_ite (fun w0 => ?_) fun _ => wp_throw (G.hE _ _)
  obtain ⟨i, i1, i2, i3⟩ := ((y1 0).wc hw) 68719477392 boolFalseName (by simp [pinCells])
  refine wp_ev i2 (wp_popS (wp_seqS ?_))
  have hbd := y.Q.inv.nam.bd
  have hn : y.Nm (nw i) boolFalseName := ⟨i, rfl, by omega, i3⟩
  refine y.callR (y.dec.mem ((y.le_dec (k := 0) (Z := NoW)).mem ((y1 0).mem hm fun _ q => q.elim) fun _ q => q.elim) ((y.le_dec (k := 0) (Z := NoW)).nm hn)) fun w' s2 z z1 zt zm hw' => wp_pure ?_
  show wp _ _ _ _
  refine wp_ite (fun w1 => wp_pure ⟨rfl, y3 w0, ?_, z, fun k => (y1 k).trans (z1 k NoW) (Nat.le_refl _), zt.trans y2⟩) fun _ => wp_throw (G.hE _ _)
  have w1 : w' = 0 := w1
  rw [hw'] at w1
  have := posW_none (fun j hj => by have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; omega) w1
  intro hin
  exact absurd (List.findIdx?_eq_none_iff.1 this _ hin) (by simp)

/-- The cell with the address of the array of the openings. -/
def MpZ (q : W) : Prop := q = 292057776368

set_option maxRecDepth 20000 in
/-- **The array of the openings**: nothing is opened yet. -/
theorem Kx.mparInit (x : Kx V G g0 s) {n : Nat} (hn : n ≤ 16384) :
    wp ((Nm.l_xalloc C ((nw n + 1) <<< (3 : Nat))).call (fun w => PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0))
        (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (3 : Nat)) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) (0 :: w :: [nw n])).seqS
          fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776368 (x.getD 1 0)) (PM.pure (SR.norm x)))) PM.throw)
      (fun o s' => o = .norm [nw n] ∧ ∃ (y : Kx V G g0 s') (mp : W), x.Le x.top MpZ y ∧ s'.mem 292057776368 = mp ∧ mp.toNat = x.top ∧ x.top + 8 * n ≤ y.top ∧ ∀ i, i < n → s'.mem (pr8 mp i) = 0) X s := by
  have e : ((nw n + 1) <<< (3 : Nat) : W) = nw (8 * (n + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (nw (8 * (n + 1))).toNat = 8 * (n + 1) by unfold nw; rw [BitVec.toNat_ofNat]; omega, BitVec.toNat_shiftLeft, show nw n + 1 = nw (n + 1) by rw [← nwA]; rfl, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [e]
  refine wp_call ((xalloc_wp x.dec (n := 8 * (n + 1)) (by omega)).imp (fun mp s2 ⟨y, y1, y2, y3, _⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have y2 : mp.toNat = x.top := y2
  have y3 : x.top + 8 * (n + 1) ≤ y.top := y3
  have x8 := x.t8; have xl := x.tl; have xh := y.th
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  refine wp_count (a := 0) (b := 2) (n := n) (by omega) (fun i vs s3 => i ≤ n ∧ ∃ z : Kx V G g0 s3, vs = [nw i, mp, nw n] ∧ x.Le x.top NoW z ∧ x.top + 8 * n ≤ z.top ∧ ∀ j, j < i → s3.mem (pr8 mp j) = 0)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, y, rfl, xy, by omega, fun _ q => absurd q (Nat.not_lt_zero _)⟩
  · rintro i vs s3 hi ⟨-, z, rfl, z1, z2, z3⟩
    have ei := (pr8_nat (p := mp) (j := i) (by omega) (by omega)).1
    obtain ⟨e1, u, u1, u2⟩ := z.dec.stA (a := pr8 mp i) 0 (by omega) (by omega) (by omega)
    refine wp_upd e1 (wp_pure ⟨hi, u, by show [nw i + 1, _, _] = _; rw [nw_succ], (z1.trans z.le_dec (Nat.le_refl _)).trans (u1.mono (by omega) fun _ q => q) (Nat.le_refl _), by rw [u2]; exact z2, fun j hj => ?_⟩)
    show upd1 s3.mem (pr8 mp i) 0 (pr8 mp j) = 0
    by_cases c : j = i
    · subst c; exact upd1_self s3.mem (pr8 mp j) 0
    · have ej := (pr8_nat (p := mp) (j := j) (by omega) (by omega)).1
      exact (upd1_ne (a := pr8 mp i) s3.mem 0 (show pr8 mp j ≠ pr8 mp i from fun q => by have := congrArg BitVec.toNat q; omega)).trans (z3 j (by omega))
  · rintro vs s3 ⟨-, z, rfl, z1, z2, z3⟩
    show wp _ _ _ _
    obtain ⟨e1, u, u1, u2⟩ := z.wcel (a := 292057776368) mp (by decide) (by decide)
    refine wp_upd e1 (wp_pure ⟨rfl, u, mp, z1.no.trans (u1 x.top) (Nat.le_refl _), upd1_self s3.mem (292057776368 : W) mp, y2, by rw [u2]; exact z2, fun j hj => ?_⟩)
    have ej := (pr8_nat (p := mp) (j := j) (by omega) (by omega)).1
    exact (upd1_ne (a := 292057776368) s3.mem mp (show pr8 mp j ≠ 292057776368 from fun q => by have := congrArg BitVec.toNat q; rw [show (292057776368 : W).toNat = 292057776368 from rfl] at this; omega)).trans (z3 j hj)

set_option maxRecDepth 20000 in
/-- **The column of the formers' types** starts as the declared types. -/
theorem Kx.cvInit (x : Kx V G g0 s) (hT : x.Tab pl B) :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0))
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (292058824704 + x.getD 0 0 <<< (6 : Nat) + 4)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + x.getD 0 0 <<< (6 : Nat) + 8) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))
      [0, nw B.tys.length])
      (fun o s' => (∃ a, o = .norm [a, nw B.tys.length]) ∧ ∃ y : Kx V G g0 s', x.Lt x.top NoW (CvC B) y ∧ ∀ i, i < B.tys.length → ∃ w, ld32 C s'.mem (rwT i + 8) = some w ∧ y.D w (B.tv i).type) X s := by
  have hnt := hT.ntl
  have num : ∀ {j}, j < B.tys.length → (rwT j + 8).toNat = 292058824704 + 64 * j + 8 ∧ (rwT j + 8).toNat % 4 = 0 ∧ TbA (rwT j + 8) := fun {j} hj => by
    have n := row_num (T := 292058824704) (i := j) (o := 8) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
    exact ⟨n.1, n.2.1 (by decide), n.2.2⟩
  refine wp_count (a := 0) (b := 1) (n := B.tys.length) (by omega) (fun i vs s3 => i ≤ B.tys.length ∧ ∃ z : Kx V G g0 s3, vs = [nw i, nw B.tys.length] ∧ x.Lt x.top NoW (CvC B) z ∧ ∀ j, j < i → ∃ w, ld32 C s3.mem (rwT j + 8) = some w ∧ z.D w (B.tv j).type)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, fun _ q => absurd q (Nat.not_lt_zero _)⟩
  · rintro i vs s3 hi ⟨-, z, rfl, z1, z2⟩
    obtain ⟨t, t1, t2⟩ := ((z1.tab hT (fun _ q => q.elim) fun b hb q => hb.ph hnt (.inl q)).ty i hi).ty
    have ety : (B.tv i).type = B.tys[i].ty := by unfold BlE.tv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    obtain ⟨n1, n2, n3⟩ := num hi
    obtain ⟨m', e1, e2, u, u1, u2⟩ := z.dec.wrow t n2 n3
    have zu : z.Lt z.top NoW (CvC B) u := ((z.le_dec (k := z.top)).ltN).trans ((u1 z.top NoW).mono (Nat.le_refl _) (fun _ q => q) fun b e => ⟨i, hi, by subst e; exact n1⟩) (Nat.le_refl _)
    refine wp_ev t1 (wp_upd e1 (wp_pure ⟨hi, u, by show [nw i + 1, _] = _; rw [nw_succ], z1.trans zu z1.top, fun j hj => ?_⟩))
    by_cases c : j = i
    · subst c; exact ⟨t, by rw [e2, lo32_of t2.lt32], by rw [ety]; exact zu.den t2⟩
    · obtain ⟨w, w1, w2⟩ := z2 j (by omega)
      obtain ⟨k1, k2, k3⟩ := num (j := j) (by omega)
      exact ⟨w, ((u1 0 NoW).hw _ k2 k3 fun q => c (by have := congrArg BitVec.toNat q; omega)).trans w1, zu.den w2⟩
  · rintro vs s3 ⟨-, z, rfl, z1, z2⟩
    exact ⟨⟨_, rfl⟩, z, z1, z2⟩

/-- **The formers at their telescopes, over the true answers.** -/
theorem BlE.reduceRun {B : BlE} {ops : CheckerOps CheckM} {env : Env} (h : ∀ i, i < B.tys.length → reduceMember ops env (B.mbr ns i (B.tv i).type) B.np = .ok (B.mbr ns i (cvZ cv i))) :
    reduceMembers ops env (B.shp ns).nP (B.shp ns).members = .ok (B.shc ns cv).members :=
  reduceMembers_map (f := fun i => B.mbr ns i (B.tv i).type) (g := fun i => B.mbr ns i (cvZ cv i)) fun j hj => h j (List.mem_range.1 hj)

theorem Fd_redMember (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 101, 100, 117, 99, 101, 95, 109, 101, 109, 98, 101, 114]) [a] = Nm.l_ind_reduce_member C a := by unfold Fd; rw [Nm.F_ind_reduce_member hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Every former at its telescope.** -/
theorem Kx.Phs.reduceAll {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap []) (hc : ∀ i, i < B.tys.length → cv[i]? = some (B.tv i).type) (hM : ∀ cv', x.Mpr B cv' p cap b) (Y : Gy G) :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0))
      (fun x => ((Fd C Nm.prog (nm [105, 110, 100, 95, 114, 101, 100, 117, 99, 101, 95, 109, 101, 109, 98, 101, 114]) [x.getD 0 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))
      [0, nw B.tys.length])
      (fun o s' => (∃ a, o = .norm [a, nw B.tys.length]) ∧ ∃ (y : Kx V G g0 s') (cv' : List Expr), x.Lt x.top CsZ (CvC B) y ∧ y.Phw pl B ns F cv' p cap [] b ∧
        ∀ m, y.P m → x.P m ∧ ∀ u, reduceMembers (semOps V G.env m.M u) G.env (B.shp ns).nP (B.shp ns).members = .ok (B.shc ns cv').members) X s := by
  have hnt := h.tab.ntl
  refine wp_count (a := 0) (b := 1) (n := B.tys.length) (by omega) (fun i vs s3 => i ≤ B.tys.length ∧ ∃ (y : Kx V G g0 s3) (cv' : List Expr), vs = [nw i, nw B.tys.length] ∧ x.Lt x.top CsZ (CvC B) y ∧ y.Phs pl B ns F cv' p cap [] ∧ (∀ c, y.Mpr B c p cap b) ∧
      (∀ j, i ≤ j → j < B.tys.length → cv'[j]? = some (B.tv j).type) ∧ ∀ m, y.P m → x.P m ∧ ∀ u j, j < i → reduceMember (semOps V G.env m.M u) G.env (B.mbr ns j (B.tv j).type) B.np = .ok (B.mbr ns j (cvZ cv' j)))
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, cv, rfl, .refl _, h, hM, fun j _ hj => hc j hj, fun m hm => ⟨hm, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s3 hi ⟨-, y, cv', rfl, y1, y2, y3, y4, y5⟩
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog _ [nw i]) _ _) _ _ _
    rw [Fd_redMember G.hctx]
    refine wp_call (((y2.no yd).reduce Y hi (y4 i (Nat.le_refl _) hi)).imp (fun _ s4 ⟨z, t', z1, z2, z3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    show wp _ _ _ _
    have yz : y.Lt y.top CsZ (CvC B) z := (yd.ltN).trans z1 (Nat.le_refl _)
    have hlt : i < cv'.length := y2.cvl ▸ hi
    refine wp_pure ⟨hi, z, cv'.set i t', by show [nw i + 1, _] = _; rw [nw_succ], y1.trans yz y1.top, z2, fun c => (y3 c).move (yz.lw (Nat.le_refl _)) (fun q q1 q2 => yz.le.ar q q1 (by have := (y3 c).tb; have := (y3 c).bt; omega)) fun q z => z.mpa,
      fun j hj hjn => by rw [List.getElem?_set_ne (by omega)]; exact y4 j (by omega) hjn, fun m hm => ?_⟩
    obtain ⟨m1, m2⟩ := z3 m hm
    obtain ⟨m3, m4⟩ := y5 m (yd.p m m1)
    refine ⟨m3, fun u j hj => ?_⟩
    by_cases c : j = i
    · subst c
      have : cvZ (cv'.set j t') j = t' := by unfold cvZ; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]; rfl
      rw [this]; exact m2 u
    · have : cvZ (cv'.set i t') j = cvZ cv' j := by unfold cvZ; rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      rw [this]; exact m4 u j (by omega)
  · rintro vs s3 ⟨-, y, cv', rfl, y1, y2, y3, y4, y5⟩
    exact ⟨⟨_, rfl⟩, y, cv', y1, ⟨y2, y3 cv', fun q => absurd rfl q⟩, fun m hm => ⟨(y5 m hm).1, fun u => BlE.reduceRun fun j hj => (y5 m hm).2 u j hj⟩⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.noBool
#print axioms ConPanqueque.Lift.Front.Kx.mparInit
#print axioms ConPanqueque.Lift.Front.Kx.cvInit
#print axioms ConPanqueque.Lift.Front.Kx.Phs.reduceAll
