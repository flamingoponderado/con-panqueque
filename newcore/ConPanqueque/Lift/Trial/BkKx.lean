import ConPanqueque.Lift.Trial.BkKw

/-!
# Trial: the first half of `ind_gen_rec_check`

**`Kx.genHead`**: the calls after the recursors of the stream have been checked, up to `ind_gen_pvars`: the guard, the entries of the classes, the constructors, the prefix and the variables of the prefix.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

theorem PfZ.rs {q : W} (h : PfZ q) : RsI q := by
  have n : (292057776496 ≤ q.toNat ∧ q.toNat < 292057776528) ∨ (293668388864 ≤ q.toNat ∧ q.toNat < 293936824320) := by
    rcases h with h | h | h | h
    · have := h.lo; omega
    all_goals (subst h; decide)
  exact .inl (.inr (n.elim .inl fun n => .inr (.inr n)))

theorem PfZ.gz {q : W} (h : PfZ q) : GzZ q ∧ ¬ ImW q ∧ ¬ TlC q := by
  have n : (292057776496 ≤ q.toNat ∧ q.toNat < 292057776528) ∨ (293668388864 ≤ q.toNat ∧ q.toNat < 293936824320) := by
    rcases h with h | h | h | h
    · have := h.lo; omega
    all_goals (subst h; decide)
  refine ⟨.inl (.inl (.inr ?_)), fun k => by have := ownIm k; omega, fun k => ?_⟩
  · rcases n with n | n
    · exact .inl n
    · exact .inr (.inr n)
  · rcases k with k | k <;> (subst k; revert n; decide)

theorem CsZ.gz {q : W} (h : CsZ q) : GzZ q ∧ ¬ ImW q ∧ ¬ TlC q := by
  refine ⟨.inr (.inl h), fun k => ?_, fun k => ?_⟩
  · have := ownIm k; unfold CsZ QsW at h; rcases h with h | h | h <;> (subst h; revert this; decide)
  · unfold CsZ QsW at h; unfold TlC at k; rcases h with h | h | h <;> (subst h; revert k; decide)

theorem Fd_ind_elim_guard (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 101, 108, 105, 109, 95, 103, 117, 97, 114, 100]) [] = Nm.l_ind_elim_guard C := by unfold Fd; rw [Nm.F_ind_elim_guard hctx]; rfl
theorem Fd_ind_classes_nfs (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 101, 115, 95, 110, 102, 115]) [] = Nm.l_ind_classes_nfs C := by unfold Fd; rw [Nm.F_ind_classes_nfs hctx]; rfl
theorem Fd_ind_classes_ctors (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 101, 115, 95, 99, 116, 111, 114, 115]) [] = Nm.l_ind_classes_ctors C := by unfold Fd; rw [Nm.F_ind_classes_ctors hctx]; rfl
theorem Fd_ind_gen_prefix (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 112, 114, 101, 102, 105, 120]) [] = Nm.l_ind_gen_prefix C := by unfold Fd; rw [Nm.F_ind_gen_prefix hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F F' : Name → Nat → W} {cv tv : List Expr} {p p' : W} {cap cap' : Nat} {es es' : List QE} {s0 : Level}
variable {b : Nat} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} {nb : Bool} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat}

/-- The level of the eliminations. -/
theorem Kx.Elm.lvl {x : Kx V G g0 s} (h : x.Elm B) (cv : List Expr) (ns : List Nat) (s0 : Level) : x.Lv (s.mem 292057776344) (structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large) := by
  show x.Lv _ (structElimLevel (B.elim.getD .anonymous) B.elim.isSome)
  cases e : B.elim with
  | none => rw [(h.no e).2]; exact x.lv0
  | some n => exact (h.el n e).2

/-- **What the first half gives.** -/
structure GnW (env : Env) (B : BlE) (cv : List Expr) (tv : List Expr) (sl : List ClassSlot) (Ms : List TargetMajor) (el : Level) (Y : Nat → ClassCtor) (ty fts : Nat → Expr) (bs : List Expr) : Prop where
  ft : ∀ c (h : c < Ms.length), instPisWith Ms[c].ds (fts c) = some (ty c) ∧ FmR env (cvZ cv) B.tys.length Ms[c] (fts c)
  bl : bs.length = sl.length
  se : ∀ i, i < sl.length → SlE Ms (motPos sl) ty tv.length el Y sl i (tv.length + i) (bs.getD i default)
  cnt : minN sl = cB Ms Ms.length
  cb : cB Ms Ms.length < 2 ^ 20
  ml : Ms.length < 2 ^ 20

/-- The binders of the prefix. -/
theorem GnW.gnF {env : Env} {el : Level} {Y : Nat → ClassCtor} {ty fts : Nat → Expr} {bs : List Expr} (h : GnW env B cv tv sl Ms el Y ty fts bs) (hB : IhB Ms.length sl) {k np : Nat} (hok : ∀ M ∈ Ms, MjOk env np k M) : GnF Ms sl ty tv.length el Y (tv.map Expr.fvarTypeD ++ bs) where
  len := by rw [List.length_append, List.length_map, h.bl]
  min i c K ihs e := (hB c K ihs (List.mem_of_getElem? e)).1
  lvs M hM ct hc := (hok M hM).2.2.2 ct hc
  sle i hi := by
    have : (tv.map Expr.fvarTypeD ++ bs).getD (tv.length + i) default = bs.getD i default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [this]; exact h.se i hi

/-! ### The calls -/

variable {α : Type} {κ : W → PM σ α} {Q : α → St σ → Prop}

/-- There are few classes. -/
theorem Kx.ClT.few {x : Kx V G g0 s} {env : Env} {k : Nat} (h : x.ClT env k b tv sl0 sl cls Ms) : Ms.length < 2 ^ 26 := by
  obtain ⟨hi, -, h1, h2, h3, h4, -⟩ := h.ms
  have := x.th
  omega

theorem Kx.ClT.nc {x : Kx V G g0 s} {env : Env} {k : Nat} (h : x.ClT env k b tv sl0 sl cls Ms) : s.mem 292057776464 = nw Ms.length := h.cr.nc.trans (by rw [← h.len])

theorem Kx.ClT.slb {x : Kx V G g0 s} {env : Env} {k : Nat} (h : x.ClT env k b tv sl0 sl cls Ms) : sl.length < 2 ^ 27 + 1 := by
  obtain ⟨lo, -, h1, h2, h3, h4, -⟩ := h.cr.slp
  have := x.th
  omega

set_option maxHeartbeats 2000000 in
/-- **The guard.** -/
theorem Kx.GnB.guard {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t)
    (hk : ∀ w s' (y : Kx V G g0 s'), x.Le x.top NoW y → (B.elim.isSome = true → ElG s0 B.tys.length ((B.shc ns cv).withSort s0).numCtors nb Ms) → wp (κ w) Q X s') : wp (PM.call (Nm.l_ind_elim_guard C) κ PM.throw) Q X s := by
  have hd := h.no x.le_dec
  obtain ⟨hi, -, hM⟩ := hd.cl.ms
  have hf := hd.cl.few
  have hnt := hd.ph.tab.ntl
  have hct := hd.ph.tab.ncl
  have hg : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  refine wp_call ((x.dec.elimGuard (large := B.elim.isSome) (nest := nb) ?_ hd.so (k := B.tys.length) (by omega) hd.ph.tab.nt hd.ne (nC := gpo B.gm B.cts.length B.tys.length) (by omega) hd.ph.na hM (by omega) hd.cl.nc).imp
    (fun w s' ⟨y, y1, _, y3⟩ => hk w s' y (x.le_dec.trans (y1 _) (Nat.le_refl _)) (by rw [numCt]; exact y3)) fun _ _ _ q => wp_throw q)
  have e := hd.ph.elm.lg
  rw [e]
  cases B.elim.isSome <;> simp

set_option maxHeartbeats 2000000 in
/-- **The entries of the classes.** -/
theorem Kx.GnB.nfs {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) (h6 : ∀ n, F n 6 = 0)
    (hk : ∀ w s' (y : Kx V G g0 s'), x.Le x.top RsI y → y.GnB pl B ns (mk6s F Ms Ms.length) cv p cap es tv s0 b sl0 sl cls Ms nb H st l t → Ms.length < 2 ^ 20 → (∀ c (h : c < Ms.length), y.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size)) → wp (κ w) Q X s') :
    wp (PM.call (Nm.l_ind_classes_nfs C) κ PM.throw) Q X s := by
  have hd := h.no x.le_dec
  obtain ⟨hi, -, hM⟩ := hd.cl.ms
  refine wp_call ((x.dec.clssNfs hd.ph.im hM hd.cl.nc h6 hd.wk hd.rs.pr hd.rs.pb hd.rs.np hd.rs.nl).imp (fun w s' ⟨y, y1, y2, y3, y4⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top RsI y := x.le_dec.trans y1 (Nat.le_refl _)
  exact hk w s' y xy (h.mv xy (fun _ => .inl) y2 (fun n => mk6s_ne (by decide) n _) (fun n => (mk6s_ne (by decide) n _).trans (h.ph.f8 n)) (h.ph.tl.move xy h.ph.tl.pl.2.2 fun q z k => z.sep.1.1 (.inr (.inr (.inr (.inl k)))))) y3 y4

set_option maxHeartbeats 4000000 in
/-- **The constructors of the classes.** -/
theorem Kx.GnB.ctors {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) (h0 : ∀ n c, F n (16 + c) = 0) (hnl : tv.length < 65536) (hc2 : Ms.length < 2 ^ 20) (hI : ∀ c (h : c < Ms.length), x.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size))
    (hk : ∀ w s' (y : Kx V G g0 s') F' Y Ni, x.Le x.top RsI y → y.GnB pl B ns F' cv p cap es tv s0 b sl0 sl cls Ms nb H st l t → minN sl = cB Ms Ms.length → cB Ms Ms.length < 2 ^ 20 → (∀ c, c < Ms.length → ld32 C s'.mem (cxN c + 16) = some (nw (cB Ms c))) →
      y.CtG B.names tv st.ctorNfs.toList Ms sl (cB Ms Ms.length) Y Ni → wp (κ w) Q X s') :
    wp (PM.call (Nm.l_ind_classes_ctors C) κ PM.throw) Q X s := by
  have hd := h.no x.le_dec
  obtain ⟨lo, -, hS⟩ := hd.cl.cr.slp
  have hnt := hd.ph.tab.ntl
  have hNl : B.names.length = B.tys.length := List.length_map _
  have hf1 : ∀ n, F n 1 = posW (B.names.findIdx? (· == n)) := fun n => (hd.ph.f1 n).trans rfl
  have hsl := hd.cl.slb
  have hmn : minN sl ≤ sl.length := List.length_filter_le _ _
  refine wp_call ((x.dec.clssCtors hd.rs (by omega) hnl (env := G.env) (fun M hM => by rw [hNl]; exact hd.cl.ok M hM) hd.wk hd.ph.im hf1 h0 rfl hS hd.cl.cr.ns hd.cl.ihb hd.cl.nc hc2 (fun c hc => (hI c hc).keep (by omega) x.le_dec (Nat.le_refl _) fun _ _ _ q => q)).imp
    (fun w s' ⟨y, y1, ⟨F', y2, y3⟩, y4, y5, y6, Y, Ni, y7⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top RsI y := x.le_dec.trans y1 (Nat.le_refl _)
  refine hk w s' y F' Y Ni xy (h.mv xy (fun _ => .inl) y2 (fun n => y3.1 n 1 (by decide)) (fun n => (y3.1 n 8 (by decide)).trans (h.ph.f8 n)) (h.ph.tl.move xy h.ph.tl.pl.2.2 fun q z k => z.sep.1.1 (.inr (.inr (.inr (.inl k)))))) ?_ y4 (fun c hc => (y6 c hc).2) y7
  exact nwInj (by omega) (by omega) (hd.cl.cr.nm.symm.trans y5)

set_option maxHeartbeats 4000000 in
/-- **The prefix.** -/
theorem Kx.GnB.pre {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) (hnl : tv.length < 65536) (hc2 : Ms.length < 2 ^ 20) (hmc : minN sl = cB Ms Ms.length) (hcb : cB Ms Ms.length < 2 ^ 20) (h16 : ∀ c, c < Ms.length → ld32 C s.mem (cxN c + 16) = some (nw (cB Ms c)))
    {Y : Nat → ClassCtor} {Ni : Nat → Nat × List (Nat × Nat)} (hG : x.CtG B.names tv st.ctorNfs.toList Ms sl (cB Ms Ms.length) Y Ni) {tds : List (Nat × Expr)} (htd : tv = fvL tds) {el : Level} (hel : structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large = el)
    (hk : ∀ w s' (y : Kx V G g0 s') ty fts bs, x.Le x.top PfZ y → y.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t → GnW G.env B cv tv sl Ms el Y ty fts bs → y.GnS Ms (motPos sl) ty tv.length el → y.CpS (tv.map Expr.fvarTypeD ++ bs) →
      (∀ c, c < Ms.length → ld32 C s'.mem (cxN c + 16) = some (nw (cB Ms c))) → y.CtG B.names tv st.ctorNfs.toList Ms sl (cB Ms Ms.length) Y Ni → wp (κ w) Q X s') :
    wp (PM.call (Nm.l_ind_gen_prefix C) κ PM.throw) Q X s := by
  have xd := x.le_dec (k := x.top) (Z := NoW)
  have hd := h.no xd
  obtain ⟨lo, -, hS⟩ := hd.cl.cr.slp
  obtain ⟨hi, -, hM⟩ := hd.cl.ms
  have hsl := hd.cl.slb
  have hed : tds.map (·.2) = tv.map Expr.fvarTypeD := by rw [htd, fvL_dom]
  have htl : tds.length = tv.length := by rw [htd]; unfold fvL; rw [List.length_map]
  refine wp_call ((x.dec.genPrefix (nP := tv.length) (el := el) hd.ph.s0 (by rw [← hel]; exact hd.ph.elm.lvl cv ns s0) ⟨hi, _, hM⟩ hd.rs.np hnl hc2 hd.ph.wc hd.ph.tab.ntl hd.cl.ok (cvf := cvZ cv) (fun t ht => ?_) rfl hS hd.cl.cr.ns hd.cl.nc hd.cl.len.symm hd.cl.ihb (hG.no (by omega) xd) hcb
    (fun c hc => (xd.cx16 (by omega) fun _ _ q => q).trans (h16 c hc)) htl (by rw [← htd]; exact hd.rs.pr)).imp (fun w s' ⟨y, ty, fts, bs, y1, y2, y3, y4, y5, y6, y7⟩ => ?_) fun _ _ _ q => wp_throw q)
  · have ht' : t < cv.length := by rw [hd.ph.cvl]; exact ht
    obtain ⟨w, w1, w2⟩ := hd.ph.cv t ht'
    refine ⟨w, w1, ?_⟩
    unfold cvZ
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']; exact w2
  have xy : x.Le x.top PfZ y := xd.no.trans y1 (Nat.le_refl _)
  have hP : (tv.map Expr.fvarTypeD ++ bs).length = tv.length + sl.length := by rw [List.length_append, List.length_map, y4]
  refine hk w s' y ty fts bs xy (h.lz xy fun q z => z.gz) ⟨y3, y4, y5, hmc, hcb, hc2⟩ y2 ⟨by rw [hP]; exact y6, by rw [hP]; omega, by rw [hed] at y7; exact y7⟩ (fun c hc => (xy.cx16 (by omega) fun q hq z => ?_).trans (h16 c hc)) (hG.keep (by omega) xy (Nat.le_refl _) fun q q1 q2 z => ?_)
  · rcases z with z | z | z | z
    · have := z.lo; omega
    all_goals (have hq := hq; subst z; have : 293668388864 ≤ (293668388864 + 32 * c + 16 : Nat) := by omega
               rw [← hq] at this; revert this; decide)
  · rcases z with z | z | z | z
    · have := z.lo; omega
    all_goals (subst z; revert q1; decide)

/-- What the last call writes. -/
def PxZ (q : W) : Prop := q = 292057776552

set_option maxHeartbeats 2000000 in
/-- **The variables of the prefix.** -/
theorem Kx.GnB.pva {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) {ty : Nat → Expr} {el : Level} (hG : x.GnS Ms (motPos sl) ty tv.length el) {PB : List Expr} (hP : x.CpS PB) (hl : PB.length = tv.length + sl.length)
    (hk : ∀ w s' (y : Kx V G g0 s'), x.Le x.top PxZ y → y.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t → y.Ts (s'.mem 292057776552) (tv ++ (List.range sl.length).map (slV tv.length)) → wp (κ w) Q X s') :
    wp (PM.call (Nm.l_ind_gen_pvars C) κ PM.throw) Q X s := by
  have xd := x.le_dec (k := x.top) (Z := NoW)
  have hd := h.no xd
  have hsl := hd.cl.slb
  refine wp_call ((x.dec.genPvars (hG.no xd) (n := sl.length) (((hP.no xd).rp).trans (by rw [hl])) (by omega) rfl hd.rs.pr).imp (fun w s' ⟨y, y1, y2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top PxZ y := xd.no.trans y1 (Nat.le_refl _)
  refine hk w s' y xy (h.lz xy fun q z => ?_) y2
  obtain rfl : q = _ := z
  exact ⟨.inl (.inl (.inr (.inr (.inl rfl)))), fun k => by have := ownIm k; revert this; decide, fun k => by unfold TlC at k; revert k; decide⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.GnB.guard
#print axioms ConPanqueque.Lift.Front.Kx.GnB.nfs
#print axioms ConPanqueque.Lift.Front.Kx.GnB.ctors
#print axioms ConPanqueque.Lift.Front.Kx.GnB.pre
#print axioms ConPanqueque.Lift.Front.Kx.GnB.pva
