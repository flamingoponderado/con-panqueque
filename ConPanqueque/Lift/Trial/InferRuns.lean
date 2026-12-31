import ConPanqueque.Lift.Trial.InferProj
import ConPanqueque.Lift.Trial.InferAtom
import ConPanqueque.Lift.Trial.TelApply

/-!
# Trial: the model's side of cheap inference

Runs of `ensureSort2`, of the memo `tyio`, of `inferIONode2` and of `ioVal2`, one for each kind of row.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlOps LvlCmp Atoms VRec FRec NRec K VOK TKey internV atomM whnf2 rowD nodeRow frLookup setT ensureSort2 memo2 getTyio2 putTyio2
  inferIONode2 nodeStepIO2 inferPiIO2 ioProj2 projType2 ioVal2 ioStep2 inferAtom2 walkIO2 ioK neutTag2 leaf2 fvdOf)

section
variable {α β : Type} {fs fs1 fs2 fs3 fs' : NM.L2.State}

theorem runs_rd {g : NM.L2.State → α} {G : Nat × Nat → α → K β} {r : β} (h : Runs (fun k => G k (g fs)) fs r fs') : Runs (fun k => K.read g >>= G k) fs r fs' :=
  (Runs.read g fs).bind h

theorem runs_lf {m : NM.L2.M α} {G : Nat × Nat → α → K β} {a : α} {r : β} (h1 : m fs = .ok (a, fs1)) (h : Runs (fun k => G k a) fs1 r fs') :
    Runs (fun k => K.lift m >>= G k) fs r fs' :=
  (runs_lift (m := fun _ => m) (K0 := 0) fun _ _ => h1).bind h

theorem runs_ev {ops : AtomOps} {n f v : Nat} {G : Nat × Nat → Nat → K β} {r : β} (h1 : Evals ops false n f fs v fs1) (h : Runs (fun k => G k v) fs1 r fs') :
    Runs (fun k => K.lift (NM.L2.eval ops false k.1 n f) >>= G k) fs r fs' := by
  obtain ⟨K, h1⟩ := h1
  exact (runs_lift (m := fun k => NM.L2.eval ops false k n f) (K0 := K) h1).bind h

theorem runs_if {c : Prop} [Decidable c] {A B : Nat × Nat → K β} {r : β} (hc : c) (h : Runs A fs r fs') : Runs (fun k => if c then A k else B k) fs r fs' :=
  h.eq fun k => by rw [ite_eq_left hc]

theorem runs_el {c : Prop} [Decidable c] {A B : Nat × Nat → K β} {r : β} (hc : ¬ c) (h : Runs B fs r fs') : Runs (fun k => if c then A k else B k) fs r fs' :=
  h.eq fun k => by rw [ite_eq_right hc]

theorem runs_sn {G : Nat × Nat → Unit → K β} {r : β} (h : Runs (fun k => G k ()) fs r fs') : Runs (fun k => K.snap >>= G k) fs r fs' := (runs_snap fs).bind h
end

section
variable {ops : AtomOps} {io : InstOps} {lo : LvlOps} {cmp : LvlCmp} {Wh Wc Io : Nat × Nat → Nat → K Nat} {In St Pr : Nat × Nat → Nat → Nat → K Nat} {fs fs1 fs2 fs3 fs4 fs5 fs6 fs7 fs8 fs9 fs' : NM.L2.State}

theorem runs_es_sort {t l : Nat} (h : rowD fs t = .sort l) : Runs (fun k => ensureSort2 (Wh k) t) fs l fs := by
  unfold ensureSort2; refine runs_rd ?_; rw [h]; exact Runs.pure _ _

theorem runs_es_wh {t w l : Nat} (h1 : ∀ l, rowD fs t ≠ .sort l) (h2 : ∀ n f, rowD fs t ≠ .pi n f) (h3 : Runs (fun k => Wh k t) fs w fs1) (h4 : rowD fs1 w = .sort l) :
    Runs (fun k => ensureSort2 (Wh k) t) fs l fs1 := by
  unfold ensureSort2; refine runs_rd ?_
  have key : Runs (fun k => Wh k t >>= fun w => K.read (fun s => rowD s w) >>= fun r' => match r' with
        | .sort l => pure l
        | _ => K.fail .internal) fs l fs1 := by
    refine h3.bind ?_
    refine runs_rd ?_; (try dsimp only); rw [h4]; exact Runs.pure _ _
  cases hr : rowD fs t with
  | sort l => exact absurd hr (h1 l)
  | pi n f => exact absurd hr (h2 n f)
  | _ => exact key

theorem runs_ty_hit {k : TKey} {t : Nat} {c : Nat × Nat → K Nat} (h : NM.assoc k fs.c.t.tyio = some t) : Runs (fun i => memo2 (getTyio2 k) (putTyio2 k) (c i)) fs t fs := by
  unfold memo2 getTyio2; refine runs_rd ?_; (try dsimp only); rw [h]; exact Runs.pure _ _

theorem runs_ty_miss {k : TKey} {t : Nat} {c : Nat × Nat → K Nat} (h : NM.assoc k fs.c.t.tyio = none) (h1 : Runs c fs t fs1) :
    Runs (fun i => memo2 (getTyio2 k) (putTyio2 k) (c i)) fs t (setT (addTy k t) fs1) := by
  unfold memo2 getTyio2; refine runs_rd ?_; (try dsimp only); rw [h]
  refine h1.bind ?_
  exact Runs.bind (a := ()) (g := fun _ _ => pure t) (Runs.mk0 (0) [NM.L2.absOrg fs1] (fun _ _ _ _ => rfl)) (Runs.pure _ _)

/-! ### A node -/

variable {n f : Nat}

theorem runs_in_bvar {i t : Nat} (h : nodeRow fs n = some (.bvar i)) (h0 : frLookup fs f i ≠ 0) (h1 : Runs (fun k => Io k (frLookup fs f i)) fs t fs') :
    Runs (fun k => inferIONode2 ops (leaf2 ops lo) k.1 (Io k) (St k) n f) fs t fs' := by
  unfold inferIONode2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only); exact runs_el h0 h1

theorem runs_in_const {c ls v t : Nat} (h : nodeRow fs n = some (.const c ls)) (h0 : Evals ops false n f fs v fs1) (h1 : Runs (fun k => Io k v) fs1 t fs') :
    Runs (fun k => inferIONode2 ops (leaf2 ops lo) k.1 (Io k) (St k) n f) fs t fs' := by
  unfold inferIONode2; refine runs_rd ?_; (try dsimp only); rw [h]; exact runs_ev h0 h1

theorem runs_in_sort {l l1 l2 t : Nat} {fr : FRec} (h : nodeRow fs n = some (.sort l)) (hf : fs.frames[f]? = some fr) (h1 : atomM (fun a => ops.linst a l fr.inst) fs = .ok (l1, fs1))
    (h2 : atomM (fun a => lo.succ a l1) fs1 = .ok (l2, fs2)) (h3 : internV (.sort l2) fs2 = .ok (t, fs')) :
    Runs (fun k => inferIONode2 ops (leaf2 ops lo) k.1 (Io k) (St k) n f) fs t fs' := by
  unfold inferIONode2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  show Runs (fun _ => NM.L2.sortTy2 ops lo n f) _ _ _
  unfold NM.L2.sortTy2; refine runs_rd ?_; (try dsimp only); rw [h, hf]; (try dsimp only)
  exact runs_lf h1 (runs_lf h2 (runs_lift (m := fun _ => internV (.sort l2)) (K0 := 0) fun _ _ => h3))

theorem runs_in_lit {kd x t : Nat} (h : nodeRow fs n = some (.lit kd x)) (h1 : Runs (fun _ => NM.L2.litTyV2 kd x) fs t fs') :
    Runs (fun k => inferIONode2 ops (leaf2 ops lo) k.1 (Io k) (St k) n f) fs t fs' := by
  unfold inferIONode2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  refine Runs.eq h1 fun _ => ?_
  show NM.L2.litTy2 n fs = _
  unfold NM.L2.litTy2 NM.L2.litTyV2
  rw [read_bind, read_bind]; (try dsimp only); rw [h]; rfl

theorem runs_in_val {g v t : Nat} (h : (∃ a x hd, nodeRow fs n = some (.app a x hd)) ∨ ∃ a x hd, nodeRow fs n = some (.letE a x hd)) (h0 : NM.L2.frFor f n fs = .ok (g, fs1))
    (h1 : Evals ops false n g fs1 v fs2) (h2 : Runs (fun k => Io k v) fs2 t fs') : Runs (fun k => inferIONode2 ops (leaf2 ops lo) k.1 (Io k) (St k) n f) fs t fs' := by
  unfold inferIONode2; refine runs_rd ?_; (try dsimp only)
  rcases h with ⟨a, x, hd, h⟩ | ⟨a, x, hd, h⟩ <;> (rw [h]; exact runs_lf h0 (runs_ev h1 h2))

theorem runs_in_node {g t : Nat} (h : (∃ a b, nodeRow fs n = some (.pi a b)) ∨ ∃ a b c, nodeRow fs n = some (.proj a b c)) (h0 : NM.L2.frFor f n fs = .ok (g, fs1))
    (h1 : Runs (fun k => memo2 (getTyio2 (.node n g)) (putTyio2 (.node n g)) (St k n g)) fs1 t fs') : Runs (fun k => inferIONode2 ops (leaf2 ops lo) k.1 (Io k) (St k) n f) fs t fs' := by
  unfold inferIONode2; refine runs_rd ?_; (try dsimp only)
  rcases h with ⟨a, b, h⟩ | ⟨a, b, c, h⟩ <;> (rw [h]; exact runs_lf h0 h1)

theorem runs_st_pi {dn bn td u1 d x g tb u2 l t : Nat} (h : nodeRow fs n = some (.pi dn bn)) (h1 : Runs (fun k => In k dn f) fs td fs1) (h2 : Runs (fun k => ensureSort2 (Wh k) td) fs1 u1 fs2)
    (h3 : Evals ops false dn f fs2 d fs3) (h4 : NM.L2.fresh2 (fvdOf fs3 f) d fs3 = .ok (x, fs4)) (h5 : NM.L2.frMake f bn [x] fs4 = .ok (g, fs5))
    (h6 : Runs (fun k => In k bn g) fs5 tb fs6) (h7 : Runs (fun k => ensureSort2 (Wh k) tb) fs6 u2 fs7) (h8 : atomM (fun a => lo.imax a u1 u2) fs7 = .ok (l, fs8))
    (h9 : internV (.sort l) fs8 = .ok (t, fs')) : Runs (fun k => nodeStepIO2 ops lo k.1 (Wh k) (In k) (Pr k) n f) fs t fs' := by
  unfold nodeStepIO2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  unfold inferPiIO2
  refine runs_sn ?_
  refine h1.bind ?_
  refine h2.bind ?_
  refine runs_ev h3 ?_
  refine runs_lf h4 ?_
  refine runs_lf h5 ?_
  refine runs_sn ?_
  refine h6.bind ?_
  refine h7.bind ?_
  refine runs_lf h8 ?_
  exact runs_lift (m := fun _ => internV (.sort l)) (K0 := 0) fun _ _ => h9

theorem runs_st_proj {G : Nat × Nat → Nat → Nat → Nat → K Bool} {sn i x tp subj t : Nat} (h : nodeRow fs n = some (.proj sn i x)) (h1 : Runs (fun k => In k x f) fs tp fs1)
    (h2 : Evals ops false x f fs1 subj fs2) (h3 : (rowD fs2 tp).kind ≠ 6) (h4 : Runs (fun k => projType2 ops io k.1 (G k) (Wh k) pure sn i tp subj) fs2 t fs') :
    Runs (fun k => nodeStepIO2 ops lo k.1 (Wh k) (In k) (ioProj2 ops io k.1 (G k) (Wh k) (In k)) n f) fs t fs' := by
  unfold nodeStepIO2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  unfold ioProj2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  refine h1.bind ?_
  refine runs_ev h2 ?_
  refine runs_rd ?_; (try dsimp only)
  rw [show ((rowD fs2 tp).kind != 6) = true from bne_iff_ne.mpr h3]; exact h4

/-! ### A value -/

variable {v : Nat}

theorem runs_io_atom {r : VRec} {t : Nat} (hr : rowD fs v = r) (hk : 1 ≤ r.kind ∧ r.kind ≤ 4) (h : Runs (fun k => inferAtom2 ops io lo k.1 r) fs t fs') :
    Runs (fun k => ioStep2 ops io lo cmp k.1 (Wc k) (Wh k) (Io k) v) fs t fs' := by
  unfold ioStep2; refine runs_rd ?_; (try dsimp only); rw [hr]
  cases r <;> first | exact h | (exfalso; revert hk; simp [VRec.kind])

theorem runs_io_app {h t t1 : Nat} {args : List Nat} (hr : rowD fs v = .app h args) (hk : ioK (rowD fs h).kind = true) (h1 : Runs (fun k => Io k h) fs t1 fs1)
    (h2 : Runs (fun k => walkIO2 ops k.1 (Wh k) t1 args) fs1 t fs') : Runs (fun k => ioStep2 ops io lo cmp k.1 (Wc k) (Wh k) (Io k) v) fs t fs' := by
  unfold ioStep2; refine runs_rd ?_; (try dsimp only); rw [hr]; (try dsimp only)
  refine runs_rd ?_; (try dsimp only); rw [hk]; exact h1.bind h2

theorem runs_io_proj {sn i subj tp t : Nat} (hr : rowD fs v = .proj sn i subj) (h1 : Runs (fun k => Io k subj) fs tp fs1) (h3 : (rowD fs1 tp).kind ≠ 6)
    (h4 : Runs (fun k => projType2 ops io k.1 (NM.L2.guard2 ops io cmp k.1 (Wh k) (Io k)) (Wh k) pure sn i tp subj) fs1 t fs') :
    Runs (fun k => ioStep2 ops io lo cmp k.1 (Wc k) (Wh k) (Io k) v) fs t fs' := by
  unfold ioStep2; refine runs_rd ?_; (try dsimp only); rw [hr]; (try dsimp only)
  refine h1.bind ?_
  refine runs_rd ?_; (try dsimp only)
  rw [show ((rowD fs1 tp).kind != 6) = true from bne_iff_ne.mpr h3]; exact h4

theorem runs_io_let {a x hd r t : Nat} (hr : rowD fs v = .thunk n f) (hn : nodeRow fs n = some (.letE a x hd)) (h1 : Runs (fun k => Wc k v) fs r fs1) (h2 : r ≠ v)
    (h3 : Runs (fun k => Io k r) fs1 t fs') : Runs (fun k => ioStep2 ops io lo cmp k.1 (Wc k) (Wh k) (Io k) v) fs t fs' := by
  unfold ioStep2; refine runs_rd ?_; (try dsimp only); rw [hr]; (try dsimp only)
  refine runs_rd ?_; (try dsimp only); rw [hn]; (try dsimp only)
  refine h1.bind ?_; (try dsimp only); exact runs_el h2 h3

theorem runs_io_red {a x hd hv r t : Nat} (hr : rowD fs v = .thunk n f) (hn : nodeRow fs n = some (.app a x hd)) (h0 : Evals ops false hd f fs hv fs1)
    (hk : (rowD fs1 hv).kind = 5 ∨ (rowD fs1 hv).kind = 9) (h1 : Runs (fun k => Wc k v) fs1 r fs2) (h2 : r ≠ v) (h4 : (rowD fs1 hv).kind = 5 ∨ neutTag2 fs2 r = true)
    (h3 : Runs (fun k => Io k r) fs2 t fs') : Runs (fun k => ioStep2 ops io lo cmp k.1 (Wc k) (Wh k) (Io k) v) fs t fs' := by
  unfold ioStep2; refine runs_rd ?_; (try dsimp only); rw [hr]; (try dsimp only)
  refine runs_rd ?_; (try dsimp only); rw [hn]; (try dsimp only)
  refine runs_ev h0 ?_
  refine runs_rd ?_; (try dsimp only); refine runs_if hk ?_
  refine h1.bind ?_; (try dsimp only); refine runs_el h2 ?_
  refine runs_rd ?_; (try dsimp only)
  rw [show ((rowD fs1 hv).kind == 5 || neutTag2 fs2 r) = true from by rcases h4 with h4 | h4 <;> simp [h4]]; exact h3

/-- **What `infer_val_io` computes**: a `∀` is typed as its node. -/
def ioBody (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) (Wc Wh Io : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K Nat) (v : Nat) (k : Nat × Nat) : K Nat :=
  K.read (fun s => rowD s v) >>= fun r => match r with
    | .pi pn pf => In k pn pf
    | _ => ioVal2 ops io lo cmp k.1 (Wc k) (Wh k) (Io k) v

theorem runs_iv_pi {t : Nat} (hr : rowD fs v = .pi n f) (h : Runs (fun k => In k n f) fs t fs') : Runs (ioBody ops io lo cmp Wc Wh Io In v) fs t fs' := by
  unfold ioBody; refine runs_rd ?_; (try dsimp only); rw [hr]; exact h

/-- The key of a value that is typed as a value. -/
theorem runs_iv {r : VRec} {k : TKey} {t : Nat} (hr : rowD fs v = r) (hz : r ≠ .none) (hk : OwnKey v r k)
    (h : Runs (fun i => memo2 (getTyio2 k) (putTyio2 k) (ioStep2 ops io lo cmp i.1 (Wc i) (Wh i) (Io i) v)) fs t fs') : Runs (ioBody ops io lo cmp Wc Wh Io In v) fs t fs' := by
  unfold ioBody; refine runs_rd ?_; (try dsimp only); rw [hr]
  have key : ∀ r' : VRec, rowD fs v = r' → (∀ i, ioVal2 ops io lo cmp i.1 (Wc i) (Wh i) (Io i) v fs = memo2 (getTyio2 k) (putTyio2 k) (ioStep2 ops io lo cmp i.1 (Wc i) (Wh i) (Io i) v) fs) →
      Runs (fun i => ioVal2 ops io lo cmp i.1 (Wc i) (Wh i) (Io i) v) fs t fs' := fun _ _ e => h.eq e
  cases hk with
  | plain h1 h2 =>
    subst h2
    cases r with
    | none => exact absurd rfl hz
    | lam => exact absurd h1 (by simp [VRec.isClos])
    | pi => exact absurd h1 (by simp [VRec.isClos])
    | thunk => exact absurd h1 (by simp [VRec.isClos])
    | _ => exact key _ hr fun i => by unfold ioVal2; rw [read_bind, hr]
  | thunk n f h1 h2 =>
    subst h1 h2
    exact key _ hr fun i => by unfold ioVal2; rw [read_bind, hr]
end
end ConPanqueque.Lift.Stores
