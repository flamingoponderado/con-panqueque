import ConPanqueque.NM.L2.ConvU

/-!
# NM/L2/Same: `same_closure` on ids (U6)

The closure congruence of `cv_main` (`14_cv.pk:87-145` at nm-pancake 4b647de): at two closure
or thunk rows over the same node, and at two spine rows whose recorded origins have the same
node, the frames are compared (instance, shape), and then the entries pairwise, under the
in-progress guard of the pair.

* `slotsShape2`, `shapeOf`, `shapeOf_eq`: the test of the instance word, the mask word and the
  far/count word, on rows: the instances are the same id and the slot lists have the same
  pattern of empty slots and the same ids from index 63 on.  It is L1's `slotsShape` on the
  values (`absV_eq_iff`; an id denotes `dummy` exactly when it is `0`).
* `closPair`, **`sameClos_eq`**: the closure side as a read of the state; L1's `sameClosS` is
  "guard the entry loop on the two slot lists, or decline", by that read.
* `orgOf2`, `orgPair2`, **`sameOrg_eq`**: the origin side.  The column is read oldest entry
  first (it is written once per value: `orgW`); the depth test is `fvdOf ≤ vdOf`.  L1's
  `orgPair` tests `eval e ⟨i, s⟩ = some a` for both sides, the program tests
  `tab_get(T_EV, VORG(a)) == a`: both are TRUE of every recorded origin (`State.COK.org`: the
  row of the `ev` entry; `State.COK.orgT`: the recorded frame is trimmed for the node, and
  trimming is idempotent), so the flat text has no test.  `orgOf2_app`: only a spine row has
  an origin (the program reads `VORG` at a `V_APP` only).
* `sipGuard2`, **`sim_sipGuard`**: the in-progress stack `Tabs.sip` (`SIPB`), pushed for the
  entry loop and restored at both exits.
* `pairEq2`, `entriesEq2`, `sim_pairEq`, `sim_entriesEq`: the entry loop (`infer_val_full` of
  both, `is_proof` of both, else `conv_u`).
* `same2`, **`sim_same`**: `same_closure` simulates `sameCS`, for every inference, proof test
  and `conv_u` that simulate.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap}

/-! ## Slots -/

/-- A slot id (a value id, or `0`: no binding) denotes a value. -/
def SR (s : State) (v : Nat) (X : Val) : Prop := v < s.vals.size ∧ absV s v = X

theorem SR.mono {s s' : State} {v : Nat} {X : Val} (hwf : s.WF) (hle : s.Le s')
    (h : SR s v X) : SR s' v X := ⟨hle.vlt h.1, by rw [absV_le' hwf hle h.1]; exact h.2⟩

theorem SR.vr {s : State} {v : Nat} {X : Val} (h : SR s v X) (h0 : v ≠ 0) : VR s v X :=
  ⟨⟨Nat.pos_of_ne_zero h0, h.1⟩, h.2⟩

theorem SR.setT {s : State} {v : Nat} {X : Val} (h : SR s v X) (f : Tabs → Tabs) :
    SR (L2.setT f s) v X := ⟨h.1, by rw [absV_setT]; exact h.2⟩

/-- A slot denotes `dummy` exactly when it is `0`. -/
theorem SR.dummy {s : State} (hwf : s.WF) {v : Nat} {X : Val} (h : SR s v X) :
    X.isDummy = (v == 0) := by
  rw [← h.2]
  by_cases h0 : v = 0
  · subst h0; rw [hwf.absV_zero]; rfl
  · rw [hwf.absV_ne_dummy (Nat.pos_of_ne_zero h0) h.1]
    exact (beq_false_of_ne h0).symm

/-- Slot lists. -/
def SRs (s : State) (l : List Nat) (Xs : List Val) : Prop :=
  (∀ x ∈ l, x < s.vals.size) ∧ l.map (absV s) = Xs

theorem SRs.mono {s s' : State} {l : List Nat} {Xs : List Val} (hwf : s.WF) (hle : s.Le s')
    (h : SRs s l Xs) : SRs s' l Xs :=
  ⟨fun x hx => hle.vlt (h.1 x hx), by
    rw [List.map_congr_left fun x hx => absV_le' hwf hle (h.1 x hx)]; exact h.2⟩

theorem SRs.setT {s : State} {l : List Nat} {Xs : List Val} (h : SRs s l Xs) (f : Tabs → Tabs) :
    SRs (L2.setT f s) l Xs :=
  ⟨h.1, by rw [show absV (L2.setT f s) = absV s from funext (absV_setT f s)]; exact h.2⟩

theorem SRs.nil {s : State} : SRs s [] [] := ⟨fun _ h => (nomatch h), rfl⟩

theorem SRs.cons {s : State} {p : Nat} {ps : List Nat} {Xs : List Val} (h : SRs s (p :: ps) Xs) :
    ∃ P Ps, Xs = P :: Ps ∧ SR s p P ∧ SRs s ps Ps :=
  ⟨_, _, h.2.symm, ⟨h.1 p List.mem_cons_self, rfl⟩,
    ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), rfl⟩⟩

/-- **The shapes of two frame rows agree** (`14_cv.pk:108-110`: the mask word and the word
of the far list and the entry count): the same slots are empty, and the ids from index 63 on
are the same. -/
def slotsShape2 (l l' : List Nat) : Bool :=
  decide (l.map (· == 0) = l'.map (· == 0)) && decide (l.drop 63 = l'.drop 63)

theorem slotsShape2_eq {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {l l' : List Nat}
    (hl : ∀ x ∈ l, x < s.vals.size) (hl' : ∀ x ∈ l', x < s.vals.size) :
    slotsShape (l.map (absV s)) (l'.map (absV s)) = slotsShape2 l l' := by
  have hd : ∀ {m : List Nat}, (∀ x ∈ m, x < s.vals.size) →
      (m.map (absV s)).map Val.isDummy = m.map (· == 0) := by
    intro m hm
    rw [List.map_map]
    exact List.map_congr_left fun x hx => SR.dummy hwf ⟨hm x hx, rfl⟩
  have h63 : (l.map (absV s)).drop 63 = (l'.map (absV s)).drop 63 ↔ l.drop 63 = l'.drop 63 := by
    rw [← List.map_drop, ← List.map_drop]
    refine ⟨map_inj_on fun x hx y hy hxy => ?_, fun h => by rw [h]⟩
    exact (absV_eq_iff hwf hinj (hl x (List.mem_of_mem_drop hx))
      (hl' y (List.mem_of_mem_drop hy))).mp hxy
  unfold slotsShape slotsShape2
  rw [hd hl, hd hl']
  by_cases h : l.drop 63 = l'.drop 63
  · rw [decide_eq_true (h63.mpr h), decide_eq_true h]
  · rw [decide_eq_false (mt h63.mp h), decide_eq_false h]

/-- **The frames of the two sides**: the same instance id and the same shape; the two slot
lists. -/
def shapeOf (s : State) (fa fb : Nat) : Option (List Nat × List Nat) :=
  match s.frames[fa]?, s.frames[fb]? with
  | some x, some y =>
    if x.inst = y.inst ∧ slotsShape2 x.slots y.slots = true then some (x.slots, y.slots) else none
  | _, _ => none

theorem shapeOf_eq {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {fa fb : Nat} {Fa Fb : Frame}
    (ha : FR s fa Fa) (hb : FR s fb Fb) :
    ∃ sa sb, SRs s sa Fa.slots ∧ SRs s sb Fb.slots ∧
      shapeOf s fa fb =
        if Fa.inst = Fb.inst ∧ slotsShape Fa.slots Fb.slots = true then some (sa, sb) else none := by
  obtain ⟨x, ex⟩ := get_of_lt ha.1
  obtain ⟨y, ey⟩ := get_of_lt hb.1
  have hx := hwf.frames fa x ex
  have hy := hwf.frames fb y ey
  have eFa : Fa = ⟨s.atoms.inst x.inst, x.slots.map (absV s)⟩ := by rw [← ha.2, absF_of ex]
  have eFb : Fb = ⟨s.atoms.inst y.inst, y.slots.map (absV s)⟩ := by rw [← hb.2, absF_of ey]
  refine ⟨x.slots, y.slots, ⟨hx.2, by rw [eFa]⟩, ⟨hy.2, by rw [eFb]⟩, ?_⟩
  unfold shapeOf
  simp only [ex, ey]
  rw [eFa, eFb]
  dsimp only
  rw [slotsShape2_eq hwf hinj hx.2 hy.2]
  have hi : s.atoms.inst x.inst = s.atoms.inst y.inst ↔ x.inst = y.inst :=
    ⟨hinj.inst _ _ hx.1 hy.1, fun h => by rw [h]⟩
  by_cases h : x.inst = y.inst ∧ slotsShape2 x.slots y.slots = true
  · rw [ite_eq_left h, ite_eq_left ⟨hi.mpr h.1, h.2⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨hi.mp h'.1, h'.2⟩]

theorem shapeOf_lt {s : State} (hwf : s.WF) {fa fb : Nat} {sa sb : List Nat}
    (h : shapeOf s fa fb = some (sa, sb)) :
    (∀ x ∈ sa, x < s.vals.size) ∧ ∀ x ∈ sb, x < s.vals.size := by
  unfold shapeOf at h
  split at h
  · rename_i x y ex ey
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨(hwf.frames _ _ ex).2, (hwf.frames _ _ ey).2⟩
    · exact nomatch h
  · exact nomatch h

/-! ## The closure side -/

/-- The tag, node and frame of a closure or thunk row. -/
def closOf (s : State) (v : Nat) : Option (Nat × Nat × Nat) :=
  match rowD s v with
  | .lam n f => some (5, n, f)
  | .pi n f => some (6, n, f)
  | .thunk n f => some (9, n, f)
  | _ => none

/-- The tag a node gives its closure. -/
def ekind : Expr → Nat
  | .lam .. => 5
  | .forallE .. => 6
  | _ => 9

theorem closParts_none {X : Val} (h5 : kindV X ≠ 5) (h6 : kindV X ≠ 6) (h9 : kindV X ≠ 9) :
    X.closParts = none := by
  cases X <;> first | rfl | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl h9

theorem closOf_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (hv : VR s v X) :
    match closOf s v with
    | some (k, n, f) => ∃ e fr, NR s n e ∧ FR s f fr ∧
        X.closParts = some (e, fr.inst, fr.slots) ∧ k = ekind e
    | none => X.closParts = none := by
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  have hk := hv.kind hI
  rw [rowD_of hr] at hk
  unfold closOf
  rw [rowD_of hr]
  cases r with
  | lam n f =>
    obtain ⟨e, fr, hn, hf, -, h | h | h⟩ := hv.clos hI hr (.inl rfl)
    · obtain ⟨-, ty, b, rfl, rfl⟩ := h; exact ⟨_, fr, hn, hf, rfl, rfl⟩
    · exact nomatch h.1
    · exact nomatch h.1
  | pi n f =>
    obtain ⟨e, fr, hn, hf, -, h | h | h⟩ := hv.clos hI hr (.inr (.inl rfl))
    · exact nomatch h.1
    · obtain ⟨-, ty, b, rfl, rfl⟩ := h; exact ⟨_, fr, hn, hf, rfl, rfl⟩
    · exact nomatch h.1
  | thunk n f =>
    obtain ⟨e, fr, hn, hf, -, h | h | h⟩ := hv.clos hI hr (.inr (.inr rfl))
    · exact nomatch h.1
    · exact nomatch h.1
    · obtain ⟨-, rfl⟩ := h
      refine ⟨_, fr, hn, hf, rfl, ?_⟩
      obtain ⟨⟨ne, hne, hal⟩, -⟩ := hI.wf.rows v _ hr
      rw [← hn.2, absN_eq (hI.wf.nodes.kids n ne hne) hne]
      cases hrow : ne.row <;> rw [hrow] at hal <;> first | rfl | exact nomatch hal
  | _ =>
    exact closParts_none (by rw [hk]; simp [VRec.kind]) (by rw [hk]; simp [VRec.kind])
      (by rw [hk]; simp [VRec.kind])

/-- **The closure side of `same_closure` as a read**: two rows with the same tag over the same
node (`VTAG(a) == VTAG(b)`, `VA(a) == VA(b)`), frames of the same instance and shape. -/
def closPair (s : State) (a b : Nat) : Option (List Nat × List Nat) :=
  match closOf s a, closOf s b with
  | some (ka, na, fa), some (kb, nb, fb) => if ka = kb ∧ na = nb then shapeOf s fa fb else none
  | _, _ => none

theorem closPair_lt {s : State} (hwf : s.WF) {a b : Nat} {sa sb : List Nat}
    (h : closPair s a b = some (sa, sb)) :
    (∀ x ∈ sa, x < s.vals.size) ∧ ∀ x ∈ sb, x < s.vals.size := by
  unfold closPair at h
  split at h
  · split at h
    · exact shapeOf_lt hwf h
    · exact nomatch h
  · exact nomatch h

/-- What the loop on two slot lists is on the L1 side. -/
def loopS (gd : NM.M St Bool → NM.M St Bool) (infS : Val → NM.M St TVal)
    (ispS : Val → NM.M St Bool) (cuS : Val → Val → NM.M St Bool) (s : State)
    (o : Option (List Nat × List Nat)) : NM.M St Bool :=
  match o with
  | some (sa, sb) => gd (entriesEqS infS ispS cuS (sa.map (absV s)) (sb.map (absV s)))
  | none => pure false

theorem nr_inj {s : State} (hI : Inv s) {n m : Nat} {e e' : Expr} (hn : NR s n e)
    (hm : NR s m e') : e = e' ↔ n = m := by
  obtain ⟨x, hx⟩ := get_of_lt hn.1
  obtain ⟨y, hy⟩ := get_of_lt hm.1
  rw [← hn.2, ← hm.2]
  exact ⟨absN_inj hI.wf.nodes hI.inj n m x y hx hy, fun h => by rw [h]⟩

/-- **L1's `sameClosS` is the guarded loop on the slot lists of `closPair`, or declines.** -/
theorem sameClos_eq {s : State} (hI : Inv s) {a b : Nat} {X Y : Val} (ha : VR s a X)
    (hb : VR s b Y) (gd : NM.M St Bool → NM.M St Bool) (infS : Val → NM.M St TVal)
    (ispS : Val → NM.M St Bool) (cuS : Val → Val → NM.M St Bool) :
    sameClosS gd infS ispS cuS X Y = loopS gd infS ispS cuS s (closPair s a b) := by
  have ca := closOf_spec hI ha
  have cb := closOf_spec hI hb
  unfold sameClosS closPair
  cases hca : closOf s a with
  | none =>
    rw [hca] at ca
    rw [ca]
    rfl
  | some ta =>
    obtain ⟨ka, na, fa⟩ := ta
    rw [hca] at ca
    obtain ⟨ea, Fa, hna, hfa, hcpa, hka⟩ := ca
    cases hcb : closOf s b with
    | none =>
      rw [hcb] at cb
      rw [hcpa, cb]
      rfl
    | some tb =>
      obtain ⟨kb, nb, fb⟩ := tb
      rw [hcb] at cb
      obtain ⟨eb, Fb, hnb, hfb, hcpb, hkb⟩ := cb
      rw [hcpa, hcpb]
      dsimp only
      have hnn := nr_inj hI hna hnb
      obtain ⟨sa, sb, hsa, hsb, hsh⟩ := shapeOf_eq hI.wf hI.inj hfa hfb
      by_cases hk : ka = kb ∧ na = nb
      · rw [ite_eq_left hk, hsh]
        have he := hnn.mpr hk.2
        by_cases h2 : Fa.inst = Fb.inst ∧ slotsShape Fa.slots Fb.slots = true
        · rw [ite_eq_left h2, ite_eq_left ⟨he, h2.1, h2.2⟩]
          show _ = gd _
          rw [hsa.2, hsb.2]
        · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2]
          rfl
      · rw [ite_eq_right hk, ite_eq_right fun h => hk ⟨by rw [hka, hkb, h.1], hnn.mp h.1⟩]
        rfl

/-! ## The origin side -/

/-- **The origin of a value** (`VORG`, then `FVD(frame) <= VVD(value)`): the first entry
written for it, if its frame is not deeper than the value. -/
def orgOf2 (s : State) (v : Nat) : Option (Nat × Nat) :=
  match assoc v s.c.org.reverse with
  | some o => if fvdOf s o.1 ≤ vdOf s v then some o else none
  | none => none

/-- What an origin entry denotes, without its key. -/
def absOv (s : State) (o : Nat × Nat) : Expr × Inst × List Val :=
  (absN s.atoms s.nodes o.2, (absF s o.1).inst, (absF s o.1).slots)

theorem orgOf2_mem {s : State} {v : Nat} {o : Nat × Nat} (h : orgOf2 s v = some o) :
    (v, o) ∈ s.c.org := by
  unfold orgOf2 at h
  split at h
  · rename_i o' ho
    split at h
    · obtain rfl := Option.some.inj h
      exact List.mem_reverse.mp (assoc_mem ho)
    · exact nomatch h
  · exact nomatch h

/-- **Only a spine row has an origin** (the program reads `VORG` at a `V_APP` only). -/
theorem orgOf2_app {s : State} (hc : s.COK) {v : Nat} {o : Nat × Nat}
    (h : orgOf2 s v = some o) : isAppAt s v = true :=
  (hc.orgT _ (orgOf2_mem h)).1

/-- **L1's read of the origin table is the read of the column.** -/
theorem orgOf_eq {s : State} {t : St} (hI : Inv s) (hT : TRel env s t) {v : Nat} {X : Val}
    (hv : VR s v X) : t.orgOf X = (orgOf2 s v).map (absOv s) := by
  have hl : assoc X t.org = (assoc v s.c.org.reverse).map (absOv s) := by
    rw [hT.org, ← hv.2]
    exact assoc_map_key (absV s) (absOv s) v s.c.org.reverse fun p hp hpv =>
      (absV_eq_iff hI.wf hI.inj (hI.cok.org p (List.mem_reverse.mp hp)).2.2.1.2 hv.1.2).mp hpv
  unfold St.orgOf orgOf2
  rw [hl]
  cases assoc v s.c.org.reverse with
  | none => rfl
  | some o =>
    obtain ⟨-, rfl⟩ := hv
    show (if fvdOf s o.1 ≤ vdOf s v then some (absOv s o) else none) =
      Option.map (absOv s) (if fvdOf s o.1 ≤ vdOf s v then some o else none)
    split <;> rfl

/-- **The origin side of `same_closure` as a read**: both values have an origin, with the same
node; frames of the same instance and shape. -/
def orgPair2 (s : State) (a b : Nat) : Option (List Nat × List Nat) :=
  match orgOf2 s a, orgOf2 s b with
  | some (fa, na), some (fb, nb) => if na = nb then shapeOf s fa fb else none
  | _, _ => none

theorem orgPair2_lt {s : State} (hwf : s.WF) {a b : Nat} {sa sb : List Nat}
    (h : orgPair2 s a b = some (sa, sb)) :
    (∀ x ∈ sa, x < s.vals.size) ∧ ∀ x ∈ sb, x < s.vals.size := by
  unfold orgPair2 at h
  split at h
  · split at h
    · exact shapeOf_lt hwf h
    · exact nomatch h
  · exact nomatch h

/-- A recorded origin: its node, its frame, and the value is the node's under the frame. -/
theorem org_row {s : State} (hI : Inv s) {v : Nat} {X : Val} (hv : VR s v X) {f n : Nat}
    (h : orgOf2 s v = some (f, n)) :
    NR s n (absN s.atoms s.nodes n) ∧ FR s f (absF s f) ∧
      NM.eval (absN s.atoms s.nodes n) (absF s f) = some X := by
  have hm := orgOf2_mem h
  obtain ⟨⟨fr, hfr⟩, hn, -, hev⟩ := hI.cok.org _ hm
  refine ⟨⟨hn, rfl⟩, ⟨lt_of_get hfr, rfl⟩, ?_⟩
  rw [← hv.2]
  exact hev _ (hI.cok.orgT _ hm).2

/-- **L1's `sameOrgS` at the origin table of a related state is the guarded loop on the slot
lists of `orgPair2`, or declines.** -/
theorem sameOrg_eq {s : State} {t : St} (hI : Inv s) (hT : TRel env s t) {a b : Nat}
    {X Y : Val} (ha : VR s a X) (hb : VR s b Y) (gd : NM.M St Bool → NM.M St Bool)
    (infS : Val → NM.M St TVal) (ispS : Val → NM.M St Bool) (cuS : Val → Val → NM.M St Bool) :
    sameOrgS gd t.orgOf infS ispS cuS X Y = loopS gd infS ispS cuS s (orgPair2 s a b) := by
  unfold sameOrgS orgPair orgPair2
  rw [orgOf_eq hI hT ha, orgOf_eq hI hT hb]
  cases hoa : orgOf2 s a with
  | none => rfl
  | some oa =>
    obtain ⟨fa, na⟩ := oa
    cases hob : orgOf2 s b with
    | none => rfl
    | some ob =>
      obtain ⟨fb, nb⟩ := ob
      obtain ⟨hna, hfa, hea⟩ := org_row hI ha hoa
      obtain ⟨hnb, hfb, heb⟩ := org_row hI hb hob
      have hnn := nr_inj hI hna hnb
      obtain ⟨sa, sb, hsa, hsb, hsh⟩ := shapeOf_eq hI.wf hI.inj hfa hfb
      simp only [Option.map_some, absOv]
      by_cases hk : na = nb
      · rw [ite_eq_left hk, hsh]
        have he := hnn.mpr hk
        by_cases hi : (absF s fa).inst = (absF s fb).inst
        · have hev : NM.eval (absN s.atoms s.nodes na)
              ⟨(absF s fa).inst, (absF s fb).slots⟩ = some Y := by
            rw [he, hi]; exact heb
          rw [ite_eq_left ⟨he, hi, hea, hev⟩]
          dsimp only
          unfold sameClosS
          simp only [Val.closParts]
          by_cases h2 : slotsShape (absF s fa).slots (absF s fb).slots = true
          · rw [ite_eq_left ⟨trivial, trivial, h2⟩, ite_eq_left ⟨hi, h2⟩]
            show _ = gd _
            rw [hsa.2, hsb.2]
          · rw [ite_eq_right fun h => h2 h.2.2, ite_eq_right fun h => h2 h.2]
            rfl
        · rw [ite_eq_right fun h => hi h.2.1, ite_eq_right fun h => hi h.1]
          rfl
      · rw [ite_eq_right hk, ite_eq_right fun h => hk (hnn.mp h.1)]
        rfl

/-! ## The in-progress guard -/

/-- **Run a congruence attempt on the pair `(a, b)` under the in-progress guard**
(`14_cv.pk:122-128,143`: the scan of `SIPB`, the push, the restore of `G_SIPN`; the handlers of
`Probe` restore it too). -/
def sipGuard2 (a b : Nat) (c : K Bool) : K Bool := fun s h =>
  if (a, b) ∈ s.c.t.sip then .ok false s []
  else
    match c (setT (fun t => { t with sip := (a, b) :: s.c.t.sip }) s) h with
    | .ok r s' seg => .ok r (setT (fun t => { t with sip := s.c.t.sip }) s') seg
    | .out s' seg => .out (setT (fun t => { t with sip := s.c.t.sip }) s') seg
    | .err e => .err e

theorem Inv.setSip {s : State} (hI : Inv s) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, VOK s p.1 ∧ VOK s p.2) :
    Inv (setT (fun t => { t with sip := l }) s) ∧ s.Le (setT (fun t => { t with sip := l }) s) := by
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok fun t => { t with sip := l }
  exact ⟨⟨hwf, hc, hI.inj, hI.wcc, hI.w, hI.red, hI.unf,
    hI.ty.setT' _ rfl rfl rfl ⟨hI.ty.cv.pos, hI.ty.cv.neg, hl, hI.ty.cv.prf, hI.ty.cv.guard⟩,
    hI.cov.setT hI.wf _, hI.fixC_setT _ rfl, hI.fixW_setT _ rfl⟩, hle⟩

theorem TRel.setSip {s : State} {t : St} (hT : TRel env s t) (l : List (Nat × Nat))
    (L : List (Val × Val)) (hL : L = l.map (absSp s)) :
    TRel env (setT (fun t => { t with sip := l }) s) { t with sip := L } := by
  exact hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨by rw [absIo_setT]; exact hT.ty.tyio, by rw [absTf_setT]; exact hT.ty.tyf,
      by rw [absCk_setT]; exact hT.ty.chk,
      ⟨by rw [absPr_setT]; exact hT.ty.cv.pos, by rw [absPr_setT]; exact hT.ty.cv.neg,
        by rw [absSp_setT]; exact hL, hT.ty.cv.sipOn, by rw [absPf_setT]; exact hT.ty.cv.prf,
        by rw [absGd_setT]; exact hT.ty.cv.guard⟩⟩

/-- **The guard is L1's `sipGuard`.** -/
theorem sim_sipGuard {a b : Nat} {X Y : Val} {pre : State → Prop} {c2 : K Bool}
    {cS : NM.M St Bool} (hpre : ∀ s l, pre s → pre (setT (fun t => { t with sip := l }) s))
    (h : Sim env tr pre c2 cS BR) :
    Sim env tr (fun s => VR s a X ∧ VR s b Y ∧ pre s) (sipGuard2 a b c2) (sipGuard X Y cS)
      BR := by
  intro hh s t hI ⟨ha, hb, hp⟩ hT
  have hon := hT.ty.cv.sipOn
  have hsip := hT.ty.cv.sip
  have hok := hI.ty.cv.sip
  have hmem : (X, Y) ∈ t.sip ↔ (a, b) ∈ s.c.t.sip := by
    rw [hsip, List.mem_map]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      rw [← ha.2] at e1
      rw [← hb.2] at e2
      have h1 := (absV_eq_iff hI.wf hI.inj (hok p hp).1.2 ha.1.2).mp e1
      have h2 := (absV_eq_iff hI.wf hI.inj (hok p hp).2.2 hb.1.2).mp e2
      obtain ⟨p1, p2⟩ := p
      dsimp only at h1 h2
      rw [← h1, ← h2]; exact hp
    · exact fun h => ⟨(a, b), h, by unfold absSp; rw [ha.2, hb.2]⟩
  unfold sipGuard2 sipGuard
  rw [ite_eq_right (show ¬t.sipOn = false by rw [hon]; exact fun h => nomatch h)]
  by_cases hm : (a, b) ∈ s.c.t.sip
  · rw [ite_eq_left hm, ite_eq_left (hmem.mpr hm)]
    exact fun _ => ⟨hI, .refl _, false, t, rfl, hT, rfl, rfl⟩
  rw [ite_eq_right hm, ite_eq_right (mt hmem.mp hm)]
  have hl1 : ∀ p ∈ (a, b) :: s.c.t.sip, VOK s p.1 ∧ VOK s p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ha.1, hb.1⟩
    · exact hok p hp
  obtain ⟨hI1, hle1⟩ := hI.setSip _ hl1
  have hT1 : TRel env (setT (fun t => { t with sip := (a, b) :: s.c.t.sip }) s)
      { t with sip := (X, Y) :: t.sip } :=
    hT.setSip _ _ (by rw [hsip]; unfold absSp; simp only [List.map_cons]; rw [ha.2, hb.2])
  have g := h hh _ _ hI1 (hpre s _ hp) hT1
  have back : ∀ {s' : State} {t' : St}, Inv s' →
      (setT (fun t => { t with sip := (a, b) :: s.c.t.sip }) s).Le s' → TRel env s' t' →
      Inv (setT (fun t => { t with sip := s.c.t.sip }) s') ∧
        s.Le (setT (fun t => { t with sip := s.c.t.sip }) s') ∧
        TRel env (setT (fun t => { t with sip := s.c.t.sip }) s') { t' with sip := t.sip } := by
    intro s' t' hI' hle hT'
    have hle0 := hle1.trans hle
    obtain ⟨hI2, hle2⟩ := hI'.setSip s.c.t.sip fun p hp =>
      ⟨(hok p hp).1.mono hle0, (hok p hp).2.mono hle0⟩
    refine ⟨hI2, hle0.trans hle2, hT'.setSip _ _ ?_⟩
    rw [hsip]
    exact List.map_congr_left fun p hp => by
      unfold absSp
      rw [absV_le' hI.wf hle0 (hok p hp).1.2, absV_le' hI.wf hle0 (hok p hp).2.2]
  cases hm2 : c2 (setT (fun t => { t with sip := (a, b) :: s.c.t.sip }) s) hh with
  | err e => trivial
  | ok r s' seg =>
    rw [hm2] at g
    dsimp only
    intro hag
    obtain ⟨hI', hle, r', t', e1, hT', hc, hr⟩ := g hag
    obtain ⟨hI2, hle2, hT2⟩ := back hI' hle hT'
    refine ⟨hI2, hle2, r', { t' with sip := t.sip }, ?_, hT2, hc, hr⟩
    rw [e1]
  | out s' seg =>
    rw [hm2] at g
    dsimp only
    intro hag
    obtain ⟨hI', hle, t', e1, hT', hc⟩ := g hag
    obtain ⟨hI2, hle2, hT2⟩ := back hI' hle hT'
    refine ⟨hI2, hle2, { t' with sip := t.sip }, ?_, hT2, hc⟩
    rw [e1]

/-! ## The entry loop -/

section Loop
variable (inf2 : Nat → K T2) (isp2 : Nat → K Bool) (cu2 : Nat → Nat → K Bool)

/-- **One pair of entries** (`14_cv.pk:131-139`): the full types of both, `is_proof` of both,
else `conv_u`.  (The program collects the pairs with `p != q` first; with equal mask words
neither side of such a pair is empty.) -/
def pairEq2 (p q : Nat) : K Bool :=
  if p = q then pure true
  else if (p == 0 || q == 0) = true then pure false
  else
    inf2 p >>= fun _ =>
      inf2 q >>= fun _ =>
        isp2 p >>= fun r =>
          match r with
          | true =>
            isp2 q >>= fun r' =>
              match r' with
              | true => pure true
              | false => cu2 p q
          | false => cu2 p q

/-- The entries of two frames, pairwise. -/
def entriesEq2 : List Nat → List Nat → K Bool
  | [], [] => pure true
  | p :: ps, q :: qs => andThen2 (pairEq2 inf2 isp2 cu2 p q) (entriesEq2 ps qs)
  | _, _ => pure false

/-- The guarded loop on the slot lists a read found, or `0`. -/
def loop2 (a b : Nat) (o : Option (List Nat × List Nat)) : K Bool :=
  match o with
  | some (sa, sb) => sipGuard2 a b (entriesEq2 inf2 isp2 cu2 sa sb)
  | none => pure false

/-- **`same_closure`** (`14_cv.pk:87-145`): the closure side, then the origin side (at most
one of the two reads finds a pair: `closPair` needs closure or thunk rows, `orgPair2` spine
rows, `orgOf2_app`). -/
def same2 (a b : Nat) : K Bool :=
  (K.read (fun s => closPair s a b) >>= loop2 inf2 isp2 cu2 a b) >>= fun sc =>
    match sc with
    | true => pure true
    | false => K.read (fun s => orgPair2 s a b) >>= loop2 inf2 isp2 cu2 a b

end Loop

section LoopOK
variable {inf2 : Nat → K T2} {isp2 : Nat → K Bool} {cu2 : Nat → Nat → K Bool}
  {infS : Val → NM.M St TVal} {ispS : Val → NM.M St Bool} {cuS : Val → Val → NM.M St Bool}

theorem sim_pairEq (hinf : ∀ v X, Sim env tr (fun s => VR s v X) (inf2 v) (infS X) TR)
    (hisp : PrfSim env tr isp2 ispS) (hcu : CvSim env tr cu2 cuS) (p q : Nat) (P Q : Val) :
    Sim env tr (fun s => SR s p P ∧ SR s q Q) (pairEq2 inf2 isp2 cu2 p q)
      (pairEqS infS ispS cuS P Q) BR := by
  unfold pairEq2 pairEqS
  refine Sim.fix fun s0 hI0 ⟨hp, hq⟩ => ?_
  have hpq : P = Q ↔ p = q := by
    rw [← hp.2, ← hq.2]; exact absV_eq_iff hI0.wf hI0.inj hp.1 hq.1
  by_cases h : p = q
  · rw [ite_eq_left h, ite_eq_left (hpq.mpr h)]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_right h, ite_eq_right (mt hpq.mp h), SR.dummy hI0.wf hp, SR.dummy hI0.wf hq]
  by_cases h0 : (p == 0 || q == 0) = true
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
  have vp := hp.vr h0.1
  have vq := hq.vr h0.2
  refine Sim.bindF ((hinf p P).pre (by rintro s - rfl; exact vp)) fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF ((hinf q Q).pre (by rintro s - rfl; exact vq.mono hI0.wf hle1))
    fun _ _ s2 hI2 hle2 _ => ?_
  have hle02 := hle1.trans hle2
  refine Sim.bindF ((hisp p P).pre (by rintro s - rfl; exact vp.mono hI0.wf hle02))
    fun r r' s3 hI3 hle3 hr => ?_
  subst hr
  have hle03 := hle02.trans hle3
  cases r' with
  | false =>
    exact (hcu p q P Q).pre (by
      rintro s - rfl; exact ⟨vp.mono hI0.wf hle03, vq.mono hI0.wf hle03⟩)
  | true =>
    refine Sim.bindF ((hisp q Q).pre (by rintro s - rfl; exact vq.mono hI0.wf hle03))
      fun r r' s4 hI4 hle4 hr => ?_
    subst hr
    have hle04 := hle03.trans hle4
    cases r' with
    | true => exact Sim.pure fun _ _ _ => rfl
    | false =>
      exact (hcu p q P Q).pre (by
        rintro s - rfl; exact ⟨vp.mono hI0.wf hle04, vq.mono hI0.wf hle04⟩)

theorem sim_entriesEq (hinf : ∀ v X, Sim env tr (fun s => VR s v X) (inf2 v) (infS X) TR)
    (hisp : PrfSim env tr isp2 ispS) (hcu : CvSim env tr cu2 cuS) :
    ∀ (l l' : List Nat) (Xs Ys : List Val),
      Sim env tr (fun s => SRs s l Xs ∧ SRs s l' Ys) (entriesEq2 inf2 isp2 cu2 l l')
        (entriesEqS infS ispS cuS Xs Ys) BR
  | [], [], Xs, Ys => Sim.fix fun s0 _ ⟨h1, h2⟩ => by
    obtain rfl := h1.2
    obtain rfl := h2.2
    exact Sim.pure fun _ _ _ => rfl
  | [], q :: qs, Xs, Ys => Sim.fix fun s0 _ ⟨h1, h2⟩ => by
    obtain rfl := h1.2
    obtain ⟨Q, Qs, rfl, -, -⟩ := h2.cons
    exact Sim.pure fun _ _ _ => rfl
  | p :: ps, [], Xs, Ys => Sim.fix fun s0 _ ⟨h1, h2⟩ => by
    obtain rfl := h2.2
    obtain ⟨P, Ps, rfl, -, -⟩ := h1.cons
    exact Sim.pure fun _ _ _ => rfl
  | p :: ps, q :: qs, Xs, Ys => Sim.fix fun s0 _ ⟨h1, h2⟩ => by
    obtain ⟨P, Ps, rfl, hp, hps⟩ := h1.cons
    obtain ⟨Q, Qs, rfl, hq, hqs⟩ := h2.cons
    rw [entriesEq2, entriesEqS]
    have hm : Mono fun s => (SR s p P ∧ SR s q Q) ∧ SRs s ps Ps ∧ SRs s qs Qs :=
      fun s s' hI hle h => ⟨⟨h.1.1.mono hI.wf hle, h.1.2.mono hI.wf hle⟩,
        h.2.1.mono hI.wf hle, h.2.2.mono hI.wf hle⟩
    exact (sim_andThen hm ((sim_pairEq hinf hisp hcu p q P Q).pre fun s _ h => h.1)
      ((sim_entriesEq hinf hisp hcu ps qs Ps Qs).pre fun s _ h => h.2)).pre (by
        rintro s - rfl; exact ⟨⟨hp, hq⟩, hps, hqs⟩)

/-- The guarded loop on the slot lists of a read. -/
theorem sim_loop (hinf : ∀ v X, Sim env tr (fun s => VR s v X) (inf2 v) (infS X) TR)
    (hisp : PrfSim env tr isp2 ispS) (hcu : CvSim env tr cu2 cuS) {a b : Nat} {X Y : Val}
    {s0 : State} (ha : VR s0 a X) (hb : VR s0 b Y) {o : Option (List Nat × List Nat)}
    (ho : ∀ sa sb, o = some (sa, sb) →
      (∀ x ∈ sa, x < s0.vals.size) ∧ ∀ x ∈ sb, x < s0.vals.size) :
    Sim env tr (fun s => s = s0) (loop2 inf2 isp2 cu2 a b o)
      (loopS (sipGuard X Y) infS ispS cuS s0 o) BR := by
  unfold loop2 loopS
  cases o with
  | none => exact Sim.pure fun _ _ _ => rfl
  | some pr =>
    obtain ⟨sa, sb⟩ := pr
    obtain ⟨h1, h2⟩ := ho sa sb rfl
    dsimp only
    exact (sim_sipGuard (fun s l h => ⟨h.1.setT _, h.2.setT _⟩)
      (sim_entriesEq hinf hisp hcu sa sb _ _)).pre (by
        rintro s - rfl; exact ⟨ha, hb, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩)

/-- **`same_closure` is L1's `sameCS`**, for every inference, proof test and `conv_u` that
simulate. -/
theorem sim_same (hinf : ∀ v X, Sim env tr (fun s => VR s v X) (inf2 v) (infS X) TR)
    (hisp : PrfSim env tr isp2 ispS) (hcu : CvSim env tr cu2 cuS) :
    CvSim env tr (same2 inf2 isp2 cu2) (sameCS infS ispS cuS) := by
  intro a b X Y
  unfold same2 sameCS
  refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
  refine Sim.bindF (R := BR) ?_ fun sc sc' s1 hI1 hle1 hsc => ?_
  · refine Sim.readL fun s hI hs => ?_
    subst hs
    rw [sameClos_eq hI ha hb (sipGuard X Y) infS ispS cuS]
    exact sim_loop hinf hisp hcu ha hb fun _ _ h => closPair_lt hI.wf h
  · subst hsc
    cases sc' with
    | true => exact Sim.pure fun _ _ _ => rfl
    | false =>
      have ha1 := ha.mono hI0.wf hle1
      have hb1 := hb.mono hI0.wf hle1
      refine Sim.readL fun s hI hs => ?_
      subst hs
      refine Sim.stepS (mS' := loopS (sipGuard X Y) infS ispS cuS s (orgPair2 s a b))
        (fun s' t hI' hs' hT => ?_)
        (sim_loop hinf hisp hcu ha1 hb1 fun _ _ h => orgPair2_lt hI.wf h)
      subst hs'
      exact congrFun (sameOrg_eq hI' hT ha1 hb1 (sipGuard X Y) infS ispS cuS) t

end LoopOK

end

end NM.L2

#print axioms NM.L2.sim_same
