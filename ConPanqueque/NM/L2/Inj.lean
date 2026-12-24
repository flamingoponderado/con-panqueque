import ConPanqueque.NM.L2.Store

/-!
# NM/L2/Inj: an id denotes its value injectively

In a well-formed (hash-consed) store over injective atom stores, two node ids with the same
term are equal (`absN_inj`), and two value ids with the same value are equal (`absV_inj`).  So
the id comparisons of the flat machine are L1's structural equality tests, in both directions,
and a table keyed by ids is L1's table keyed by values.

The atom stores are hash-consed without normalisation: `Atoms.Inj` is what the level store,
the level-list store, the instance table and the name and literal stores provide.
-/

namespace NM.L2
open ConLeche

/-- The atom stores are hash-consed.  (`name` and `lit` are ghost functions on all ids; the
stores' denotations are extended injectively outside their ranges.) -/
structure Atoms.Inj (a : Atoms) : Prop where
  lvl : ∀ (i j : Nat), i < a.nl → j < a.nl → a.lvl i = a.lvl j → i = j
  lvls : ∀ (i j : Nat), i < a.nls → j < a.nls → a.lvls i = a.lvls j → i = j
  inst : ∀ (i j : Nat), i < a.nin → j < a.nin → a.inst i = a.inst j → i = j
  name : ∀ (i j : Nat), a.name i = a.name j → i = j
  lit : ∀ (k x k' x' : Nat), a.lit k x = a.lit k' x' → k = k' ∧ x = x'

theorem map_inj_on {α β : Type} {g : α → β} : ∀ {xs ys : List α},
    (∀ x ∈ xs, ∀ y ∈ ys, g x = g y → x = y) → xs.map g = ys.map g → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, hg, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hg x List.mem_cons_self y List.mem_cons_self h.1,
      map_inj_on (fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        h.2]

/-- **Node ids are injective**: equal terms, equal ids. -/
theorem absN_inj {a : Atoms} {ns : Array NEnt} (hok : NodesOK a ns) (hinj : a.Inj) :
    ∀ (n m : Nat) (e e' : NEnt), ns[n]? = some e → ns[m]? = some e' →
      absN a ns n = absN a ns m → n = m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro m e e' hn hm h
    have kid : ∀ x y, x < n → y < m → absN a ns x = absN a ns y → x = y := by
      intro x y hx hy hxy
      obtain ⟨ex, hex⟩ := get_of_lt (Nat.lt_trans hx (lt_of_get hn))
      obtain ⟨ey, hey⟩ := get_of_lt (Nat.lt_trans hy (lt_of_get hm))
      exact ih x hx y ex ey hex hey hxy
    have hk := hok.kids n e hn
    have hk' := hok.kids m e' hm
    have ha := hok.atoms n e hn
    have ha' := hok.atoms m e' hm
    rw [absN_eq hk hn, absN_eq hk' hm] at h
    refine hok.nodup n m e e' hn hm ?_
    cases hr : e.row with
    | bvar i =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rw [h]
    | sort l =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i l'
      rw [hr] at ha; rw [hr'] at ha'
      rw [hinj.lvl l l' ha ha' h]
    | const c ls =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i c' ls'
      rw [hr] at ha; rw [hr'] at ha'
      rw [hinj.name c c' h.1, hinj.lvls ls ls' ha ha' h.2]
    | lit k x =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i k' x'
      rw [(hinj.lit k x k' x' h).1, (hinj.lit k x k' x' h).2]
    | proj sn i x =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i sn' i' x'
      rw [hr] at hk; rw [hr'] at hk'
      rw [hinj.name sn sn' h.1, h.2.1,
        kid x x' (hk x (by simp [NRec.kids])) (hk' x' (by simp [NRec.kids])) h.2.2]
    | lam ty b =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i ty' b'
      rw [hr] at hk; rw [hr'] at hk'
      rw [kid ty ty' (hk ty (by simp [NRec.kids])) (hk' ty' (by simp [NRec.kids])) h.1,
        kid b b' (hk b (by simp [NRec.kids])) (hk' b' (by simp [NRec.kids])) h.2]
    | pi ty b =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i ty' b'
      rw [hr] at hk; rw [hr'] at hk'
      rw [kid ty ty' (hk ty (by simp [NRec.kids])) (hk' ty' (by simp [NRec.kids])) h.1,
        kid b b' (hk b (by simp [NRec.kids])) (hk' b' (by simp [NRec.kids])) h.2]
    | letE ty x b =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i ty' x' b'
      rw [hr] at hk; rw [hr'] at hk'
      rw [kid ty ty' (hk ty (by simp [NRec.kids])) (hk' ty' (by simp [NRec.kids])) h.1,
        kid x x' (hk x (by simp [NRec.kids])) (hk' x' (by simp [NRec.kids])) h.2.1,
        kid b b' (hk b (by simp [NRec.kids])) (hk' b' (by simp [NRec.kids])) h.2.2]
    | app f x hd =>
      cases hr' : e'.row <;> rw [hr, hr'] at h <;> simp [absNRow] at h
      rename_i f' x' hd'
      obtain ⟨hh, hhead⟩ := hok.head n e f x hd hn hr
      obtain ⟨hh', hhead'⟩ := hok.head m e' f' x' hd' hm hr'
      rw [hr] at hk; rw [hr'] at hk'
      have hf := kid f f' (hk f (by simp [NRec.kids])) (hk' f' (by simp [NRec.kids])) h.1
      have hx := kid x x' (hk x (by simp [NRec.kids])) (hk' x' (by simp [NRec.kids])) h.2
      rw [hf] at hhead
      rw [hf, hx, kid hd hd' hh hh' (hhead.trans hhead'.symm)]

/-! ## Values -/

def VRec.tag : VRec → Nat
  | .none => 0
  | .sort _ => 1
  | .lit _ _ => 2
  | .const _ _ => 3
  | .var _ _ => 4
  | .lam _ _ => 5
  | .pi _ _ => 6
  | .app _ _ => 7
  | .proj _ _ _ => 8
  | .thunk _ _ => 9

def vtag : Val → Nat
  | .dummy => 0
  | .sort _ => 1
  | .lit _ => 2
  | .const _ _ => 3
  | .var _ _ => 4
  | .lam _ _ _ _ => 5
  | .pi _ _ _ _ => 6
  | .app _ _ => 7
  | .proj _ _ _ => 8
  | .thunk _ _ _ => 9

theorem absRow_lam {s : State} (hwf : s.WF) {id n f : Nat} (hok : RowOK s id (.lam n f))
    (g : Nat → Val) : ∃ e ty b fr, s.nodes[n]? = some e ∧ s.frames[f]? = some fr ∧
      (∀ x ∈ fr.slots, x < id) ∧ absN s.atoms s.nodes n = .lam ty b ∧
      absRow s.atoms s.nodes s.frames g (.lam n f) =
        .lam ty b (s.atoms.inst fr.inst) (fr.slots.map g) := by
  obtain ⟨⟨e, ty, b, he, hrow⟩, fr, hf, hx⟩ := hok
  have hN : absN s.atoms s.nodes n =
      .lam (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
    rw [absN_eq (hwf.nodes.kids n e he) he, hrow]; rfl
  refine ⟨e, _, _, fr, he, hf, hx, hN, ?_⟩
  simp only [absRow, hN, absEnv_of hf]

theorem absRow_pi {s : State} (hwf : s.WF) {id n f : Nat} (hok : RowOK s id (.pi n f))
    (g : Nat → Val) : ∃ e ty b fr, s.nodes[n]? = some e ∧ s.frames[f]? = some fr ∧
      (∀ x ∈ fr.slots, x < id) ∧ absN s.atoms s.nodes n = .forallE ty b ∧
      absRow s.atoms s.nodes s.frames g (.pi n f) =
        .pi ty b (s.atoms.inst fr.inst) (fr.slots.map g) := by
  obtain ⟨⟨e, ty, b, he, hrow⟩, fr, hf, hx⟩ := hok
  have hN : absN s.atoms s.nodes n =
      .forallE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
    rw [absN_eq (hwf.nodes.kids n e he) he, hrow]; rfl
  refine ⟨e, _, _, fr, he, hf, hx, hN, ?_⟩
  simp only [absRow, hN, absEnv_of hf]

theorem absRow_thunk {s : State} {id n f : Nat} (hok : RowOK s id (.thunk n f))
    (g : Nat → Val) : ∃ e fr, s.nodes[n]? = some e ∧ s.frames[f]? = some fr ∧
      (∀ x ∈ fr.slots, x < id) ∧
      absRow s.atoms s.nodes s.frames g (.thunk n f) =
        .thunk (absN s.atoms s.nodes n) (s.atoms.inst fr.inst) (fr.slots.map g) := by
  obtain ⟨⟨e, he⟩, fr, hf, hx⟩ := hok
  exact ⟨e, fr, he, hf, hx, by simp only [absRow, absEnv_of hf]⟩

theorem absRow_tag {s : State} (hwf : s.WF) {id : Nat} {r : VRec} (hok : RowOK s id r)
    (g : Nat → Val) : vtag (absRow s.atoms s.nodes s.frames g r) = r.tag := by
  cases r with
  | lam n f => obtain ⟨_, _, _, _, -, -, -, -, hA⟩ := absRow_lam hwf hok g; rw [hA]; rfl
  | pi n f => obtain ⟨_, _, _, _, -, -, -, -, hA⟩ := absRow_pi hwf hok g; rw [hA]; rfl
  | _ => rfl

theorem FRec.ext' {a b : FRec} (h1 : a.inst = b.inst) (h2 : a.slots = b.slots) : a = b := by
  cases a; cases b; simp_all

/-- **Value ids are injective**: equal values, equal ids.  With `internV_spec` this is "the
constructor returns THE id of the structure". -/
theorem absV_inj {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) :
    ∀ (i j : Nat) (r r' : VRec), s.vals[i]? = some r → s.vals[j]? = some r' →
      absV s i = absV s j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro j r r' hr hr' h
    have kid : ∀ x y, x < i → y < j → absV s x = absV s y → x = y := by
      intro x y hx hy hxy
      have hxs := Nat.lt_trans hx (lt_of_get hr)
      have hys := Nat.lt_trans hy (lt_of_get hr')
      by_cases hx0 : x = 0
      · subst hx0
        by_cases hy0 : y = 0
        · exact hy0.symm
        · have := hwf.absV_ne_dummy (Nat.pos_of_ne_zero hy0) hys
          rw [← hxy, hwf.absV_zero] at this
          simp [Val.isDummy] at this
      · by_cases hy0 : y = 0
        · subst hy0
          have := hwf.absV_ne_dummy (Nat.pos_of_ne_zero hx0) hxs
          rw [hxy, hwf.absV_zero] at this
          simp [Val.isDummy] at this
        · obtain ⟨rx, hrx⟩ := get_of_lt hxs
          obtain ⟨ry, hry⟩ := get_of_lt hys
          exact ih x hx y rx ry hrx hry hxy
    have hok := hwf.rows i r hr
    have hok' := hwf.rows j r' hr'
    rw [hwf.absV_eq hr, hwf.absV_eq hr'] at h
    have htag : r.tag = r'.tag := by
      rw [← absRow_tag hwf hok (absV s), ← absRow_tag hwf hok' (absV s), h]
    have frames : ∀ (f f' : Nat) (fr fr' : FRec), s.frames[f]? = some fr →
        s.frames[f']? = some fr' → (∀ x ∈ fr.slots, x < i) → (∀ x ∈ fr'.slots, x < j) →
        s.atoms.inst fr.inst = s.atoms.inst fr'.inst →
        fr.slots.map (absV s) = fr'.slots.map (absV s) → f = f' := by
      intro f f' fr fr' hf hf' hx hx' hi hs
      have : fr = fr' := FRec.ext'
        (hinj.inst _ _ (hwf.frames f fr hf).1 (hwf.frames f' fr' hf').1 hi)
        (map_inj_on (fun x hx1 y hy1 => kid x y (hx x hx1) (hx' y hy1)) hs)
      subst this
      exact hwf.fnodup f f' fr hf hf'
    suffices hrr : r = r' by subst hrr; exact hwf.vnodup i j r hr hr'
    cases r with
    | none => cases r' <;> first | rfl | exact absurd htag (by simp [VRec.tag])
    | sort l =>
      cases r' with
      | sort l' =>
        simp only [absRow, Val.sort.injEq] at h
        rw [hinj.lvl l l' hok hok' h]
      | _ => exact absurd htag (by simp [VRec.tag])
    | lit k x =>
      cases r' with
      | lit k' x' =>
        simp only [absRow, Val.lit.injEq] at h
        rw [(hinj.lit k x k' x' h).1, (hinj.lit k x k' x' h).2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | const c ls =>
      cases r' with
      | const c' ls' =>
        simp only [absRow, Val.const.injEq] at h
        rw [hinj.name c c' h.1, hinj.lvls ls ls' hok hok' h.2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | var l ty =>
      cases r' with
      | var l' ty' =>
        simp only [absRow, Val.var.injEq] at h
        rw [h.1, kid ty ty' hok.2 hok'.2 h.2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | proj sn ix v =>
      cases r' with
      | proj sn' ix' v' =>
        simp only [absRow, Val.proj.injEq] at h
        rw [hinj.name sn sn' h.1, h.2.1, kid v v' hok.2 hok'.2 h.2.2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | app hd args =>
      cases r' with
      | app hd' args' =>
        simp only [absRow, Val.app.injEq] at h
        rw [kid hd hd' hok.1.1.2 hok'.1.1.2 h.1,
          map_inj_on (fun x hx y hy => kid x y (hok.1.2 x hx).2 (hok'.1.2 y hy).2) h.2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | lam n f =>
      cases r' with
      | lam n' f' =>
        obtain ⟨e1, ty, b, fr, he1, hf, hx, hN, hA⟩ := absRow_lam hwf hok (absV s)
        obtain ⟨e2, ty', b', fr', he2, hf', hx', hN', hA'⟩ := absRow_lam hwf hok' (absV s)
        rw [hA, hA'] at h
        simp only [Val.lam.injEq] at h
        rw [absN_inj hwf.nodes hinj n n' e1 e2 he1 he2 (by rw [hN, hN', h.1, h.2.1]),
          frames f f' fr fr' hf hf' hx hx' h.2.2.1 h.2.2.2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | pi n f =>
      cases r' with
      | pi n' f' =>
        obtain ⟨e1, ty, b, fr, he1, hf, hx, hN, hA⟩ := absRow_pi hwf hok (absV s)
        obtain ⟨e2, ty', b', fr', he2, hf', hx', hN', hA'⟩ := absRow_pi hwf hok' (absV s)
        rw [hA, hA'] at h
        simp only [Val.pi.injEq] at h
        rw [absN_inj hwf.nodes hinj n n' e1 e2 he1 he2 (by rw [hN, hN', h.1, h.2.1]),
          frames f f' fr fr' hf hf' hx hx' h.2.2.1 h.2.2.2]
      | _ => exact absurd htag (by simp [VRec.tag])
    | thunk n f =>
      cases r' with
      | thunk n' f' =>
        obtain ⟨e1, fr, he1, hf, hx, hA⟩ := absRow_thunk hok (absV s)
        obtain ⟨e2, fr', he2, hf', hx', hA'⟩ := absRow_thunk hok' (absV s)
        rw [hA, hA'] at h
        simp only [Val.thunk.injEq] at h
        rw [absN_inj hwf.nodes hinj n n' e1 e2 he1 he2 h.1,
          frames f f' fr fr' hf hf' hx hx' h.2.1 h.2.2]
      | _ => exact absurd htag (by simp [VRec.tag])

/-- **Id equality is L1's structural equality**, on the ids of a well-formed store. -/
theorem absV_eq_iff {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {i j : Nat}
    (hi : i < s.vals.size) (hj : j < s.vals.size) : absV s i = absV s j ↔ i = j := by
  obtain ⟨r, hr⟩ := get_of_lt hi
  obtain ⟨r', hr'⟩ := get_of_lt hj
  exact ⟨absV_inj hwf hinj i j r r' hr hr', fun h => by rw [h]⟩

end NM.L2
