import ConPanqueque.Prelude.Pins
import ConRon.Bridge.Checker.Decl
import ConRon.Bridge.Checker.Inv

/-! # The pin text's parsed records as interned pin sets

`decodePinsI st ds`: `decodePins` on the parsed records (`IDeclaration`s, read through the store),
building con-ron's interned pin sets (`INatOpPinSet`) from the records' own handles — nothing is
re-interned.  `decodePinsI_denote`: when the records denote `dsP`, the sets denote `decodePins dsP`
(`PinsDenote`), the relation the checker's bridge takes for its pin list. -/

namespace ConPanqueque.Prelude

open ConLeche ConRon.Arena ConRon.Bridge

/-- One operation while decoding, at handles. -/
structure PinOpI where
  pin : EIdx
  proofs : List EIdx := []
  typePins : List (NIdx × EIdx) := []

/-- One pin set while decoding, at handles. -/
structure PinAccI where
  toolchain : String
  ops : List PinOpI := []

/-- A parsed record's role (its name's single component, read through the store), its level
parameters and its type. -/
def pinRoleI (st : EStore) : IDeclaration → Option (String × List NIdx × EIdx)
  | .opaqueDecl cv _ =>
    match denoteN st.ns cv.name with
    | some (.str .anonymous r) => some (r, cv.levelParams, cv.type)
    | _ => none
  | _ => none

/-- A finished set at handles. -/
def PinAccI.finish (a : PinAccI) : Option INatOpPinSet :=
  match a.ops with
  | [dv, md, gc, la, lo, xo, sl, sr, st, ol, cn] => some
      { toolchain := a.toolchain
        divPin := dv.pin, modPin := md.pin, gcdPin := gc.pin, landPin := la.pin, lorPin := lo.pin,
        xorPin := xo.pin, shiftLeftPin := sl.pin, shiftRightPin := sr.pin,
        stringPin := st.pin, ofListPin := ol.pin
        divProofs := dv.proofs, modProofs := md.proofs, gcdProofs := gc.proofs,
        landProofs := la.proofs, lorProofs := lo.proofs, xorProofs := xo.proofs,
        shiftLeftProofs := sl.proofs, shiftRightProofs := sr.proofs,
        stringProofs := st.proofs, ofListProofs := ol.proofs, charOfNatProofs := cn.proofs
        divTypePins := dv.typePins, modTypePins := md.typePins, gcdTypePins := gc.typePins,
        landTypePins := la.typePins, lorTypePins := lo.typePins, xorTypePins := xo.typePins,
        shiftLeftTypePins := sl.typePins, shiftRightTypePins := sr.typePins,
        stringTypePins := st.typePins, ofListTypePins := ol.typePins, charOfNatTypePins := cn.typePins }
  | _ => none

def PinAccI.mapLast (a : PinAccI) (f : PinOpI → PinOpI) : Option PinAccI :=
  match a.ops.reverse with
  | [] => none
  | o :: rest => some { a with ops := (f o :: rest).reverse }

/-- The toolchain string of a `tc` record's type. -/
def tcString (st : EStore) (ty : EIdx) : Option String :=
  match denoteE st ty with
  | some (.lit (.strVal s)) => some s
  | _ => none

/-- **The records' pin sets at handles**, in the text's order. -/
def decodePinsGoI (st : EStore) (done : List INatOpPinSet) (cur : Option PinAccI) :
    List IDeclaration → Option (List INatOpPinSet)
  | [] =>
    match cur with
    | none => some done
    | some a => a.finish.map (done ++ [·])
  | d :: ds =>
    match pinRoleI st d with
    | some ("tc", [], ty) =>
      (tcString st ty).bind fun s =>
        match cur with
        | none => decodePinsGoI st done (some { toolchain := s }) ds
        | some a => a.finish.bind fun ps => decodePinsGoI st (done ++ [ps]) (some { toolchain := s }) ds
    | some ("pin", [], ty) =>
      cur.bind fun a => decodePinsGoI st done (some { a with ops := a.ops ++ [{ pin := ty }] }) ds
    | some ("proof", [], ty) =>
      (cur.bind fun a => a.mapLast fun o => { o with proofs := o.proofs ++ [ty] }).bind
        fun a => decodePinsGoI st done (some a) ds
    | some ("tpin", [n], ty) =>
      (cur.bind fun a => a.mapLast fun o => { o with typePins := o.typePins ++ [(n, ty)] }).bind
        fun a => decodePinsGoI st done (some a) ds
    | _ => none

def decodePinsI (st : EStore) (ds : List IDeclaration) : Option (List INatOpPinSet) :=
  decodePinsGoI st [] none ds

/-! ## The handles denote the decoded sets -/

/-- An operation at handles denotes one at con-leche's terms. -/
def OpRel (st : EStore) (o : PinOpI) (o' : PinOp) : Prop :=
  denoteE st o.pin = some o'.pin ∧ Frontend.denoteEList st o.proofs = some o'.proofs ∧
    TypePinsDenote st o.typePins o'.typePins

/-- The operations, pairwise. -/
def OpsRel (st : EStore) : List PinOpI → List PinOp → Prop
  | [], [] => True
  | o :: os, o' :: os' => OpRel st o o' ∧ OpsRel st os os'
  | _, _ => False

theorem opsRel_cons {st : EStore} {o : PinOpI} {os : List PinOpI} {l : List PinOp} (h : OpsRel st (o :: os) l) :
    ∃ b bs, l = b :: bs ∧ OpRel st o b ∧ OpsRel st os bs := by
  cases l with
  | nil => exact h.elim
  | cons b bs => exact ⟨b, bs, rfl, h.1, h.2⟩

theorem opsRel_nil {st : EStore} {l : List PinOp} (h : OpsRel st [] l) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => exact h.elim

def AccRel (st : EStore) (a : PinAccI) (a' : PinAcc) : Prop :=
  a.toolchain = a'.toolchain ∧ OpsRel st a.ops a'.ops

def OptRel (st : EStore) : Option PinAccI → Option PinAcc → Prop
  | none, none => True
  | some a, some a' => AccRel st a a'
  | _, _ => False

theorem denoteEList_append (st : EStore) : ∀ (xs : List EIdx) (ys : List Expr) (x : EIdx) (y : Expr),
    Frontend.denoteEList st xs = some ys → denoteE st x = some y →
    Frontend.denoteEList st (xs ++ [x]) = some (ys ++ [y])
  | [], ys, x, y, h, hx => by
    simp only [Frontend.denoteEList, Option.some.injEq] at h; subst h
    simp [Frontend.denoteEList, hx]
  | a :: as, ys, x, y, h, hx => by
    simp only [Frontend.denoteEList] at h
    split at h
    · rename_i a' as' ha has
      simp only [Option.some.injEq] at h; subst h
      simp only [List.cons_append, Frontend.denoteEList, ha, denoteEList_append st as as' x y has hx,
        List.cons_append]
    · cases h

theorem typePinsDenote_append (st : EStore) : ∀ (xs : List (NIdx × EIdx)) (ys : List (ConLeche.Name × Expr))
    (x : NIdx × EIdx) (y : ConLeche.Name × Expr),
    TypePinsDenote st xs ys → denoteN st.ns x.1 = some y.1 → denoteE st x.2 = some y.2 →
    TypePinsDenote st (xs ++ [x]) (ys ++ [y])
  | [], [], x, y, _, h1, h2 => by simp [TypePinsDenote, h1, h2]
  | a :: as, b :: bs, x, y, ⟨h1, h2, h3⟩, hx1, hx2 => ⟨h1, h2, typePinsDenote_append st as bs x y h3 hx1 hx2⟩
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim

theorem pinsDenote_append (st : EStore) : ∀ (xs : List INatOpPinSet) (ys : List NatOpPinSet)
    (x : INatOpPinSet) (y : NatOpPinSet),
    PinsDenote st xs ys → PinSetDenote st x y → PinsDenote st (xs ++ [x]) (ys ++ [y])
  | [], [], x, y, _, h => by simp [PinsDenote, h]
  | a :: as, b :: bs, x, y, ⟨h1, h2⟩, h => ⟨h1, pinsDenote_append st as bs x y h2 h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem finish_rel (st : EStore) (a : PinAccI) (a' : PinAcc) (h : AccRel st a a') (x : INatOpPinSet)
    (hx : a.finish = some x) : ∃ x', a'.finish = some x' ∧ PinSetDenote st x x' := by
  obtain ⟨ht, hops⟩ := h
  unfold PinAccI.finish at hx
  split at hx
  · rename_i dv md gc la lo xo sl sr sg ol cn he
    simp only [Option.some.injEq] at hx; subst hx
    rw [he] at hops
    obtain ⟨b0, l, e0, r0, hops⟩ := opsRel_cons hops
    obtain ⟨b1, l, e1, r1, hops⟩ := opsRel_cons hops
    obtain ⟨b2, l, e2, r2, hops⟩ := opsRel_cons hops
    obtain ⟨b3, l, e3, r3, hops⟩ := opsRel_cons hops
    obtain ⟨b4, l, e4, r4, hops⟩ := opsRel_cons hops
    obtain ⟨b5, l, e5, r5, hops⟩ := opsRel_cons hops
    obtain ⟨b6, l, e6, r6, hops⟩ := opsRel_cons hops
    obtain ⟨b7, l, e7, r7, hops⟩ := opsRel_cons hops
    obtain ⟨b8, l, e8, r8, hops⟩ := opsRel_cons hops
    obtain ⟨b9, l, e9, r9, hops⟩ := opsRel_cons hops
    obtain ⟨b10, l, e10, r10, hops⟩ := opsRel_cons hops
    have e11 := opsRel_nil hops
    subst e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1
    refine ⟨_, by unfold PinAcc.finish; rw [e0], ?_⟩
    exact ⟨ht, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1,
      r0.2.1, r1.2.1, r2.2.1, r3.2.1, r4.2.1, r5.2.1, r6.2.1, r7.2.1, r8.2.1, r9.2.1, r10.2.1,
      r0.2.2, r1.2.2, r2.2.2, r3.2.2, r4.2.2, r5.2.2, r6.2.2, r7.2.2, r8.2.2, r9.2.2, r10.2.2⟩
  · cases hx

theorem pinRole_rel (st : EStore) (d : IDeclaration) (d' : Declaration) (hd : Frontend.denoteDecl st d = some d')
    (r : String) (lps : List NIdx) (ty : EIdx) (h : pinRoleI st d = some (r, lps, ty)) :
    ∃ lps' ty', pinRole d' = some (r, lps', ty') ∧ Frontend.denoteNList st.ns lps = some lps' ∧
      denoteE st ty = some ty' := by
  cases d with
  | opaqueDecl cv v =>
    simp only [pinRoleI] at h
    split at h
    · rename_i r0 hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Frontend.denoteDecl] at hd
      split at hd
      · rename_i cv' x hcv hx
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Frontend.denoteCV] at hcv
        split at hcv
        · rename_i n lps' ty' h1 h2 h3
          simp only [Option.some.injEq] at hcv; subst hcv
          rw [hn] at h1; cases h1
          exact ⟨lps', ty', rfl, h2, h3⟩
        · cases hcv
      · cases hd
    · cases h
  | _ => simp [pinRoleI] at h

theorem denoteNList_nil {st : NStore} {l : List ConLeche.Name} (h : Frontend.denoteNList st [] = some l) :
    l = [] := by simp [Frontend.denoteNList] at h; exact h

theorem denoteNList_nil' {st : NStore} {l : List NIdx} (h : Frontend.denoteNList st l = some []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [Frontend.denoteNList] at h
    split at h <;> simp at h

theorem denoteNList_one {st : NStore} {n : NIdx} {l : List ConLeche.Name}
    (h : Frontend.denoteNList st [n] = some l) : ∃ n', l = [n'] ∧ denoteN st n = some n' := by
  simp only [Frontend.denoteNList] at h
  split at h
  · rename_i x xs hx hxs
    simp only [Frontend.denoteNList, Option.some.injEq] at hxs h
    subst hxs; exact ⟨x, h.symm, hx⟩
  · cases h

theorem denoteNList_one' {st : NStore} {l : List NIdx} {n' : ConLeche.Name}
    (h : Frontend.denoteNList st l = some [n']) : ∃ n, l = [n] ∧ denoteN st n = some n' := by
  match l, h with
  | [n], h =>
    obtain ⟨m, hm, hn⟩ := denoteNList_one h
    cases hm; exact ⟨n, rfl, hn⟩
  | [], h => simp [Frontend.denoteNList] at h
  | a :: b :: rest, h =>
    simp only [Frontend.denoteNList] at h
    split at h
    · rename_i x xs hx hxs
      simp only [Option.some.injEq, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      split at hxs <;> simp at hxs
    · cases h

theorem opsRel_append {st : EStore} : ∀ {xs : List PinOpI} {ys : List PinOp} {x : PinOpI} {y : PinOp},
    OpsRel st xs ys → OpRel st x y → OpsRel st (xs ++ [x]) (ys ++ [y])
  | [], [], x, y, _, h => ⟨h, trivial⟩
  | _ :: as, _ :: bs, x, y, ⟨h1, h2⟩, h => ⟨h1, opsRel_append h2 h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem opsRel_snoc {st : EStore} : ∀ {xs : List PinOpI} {x : PinOpI} {ys : List PinOp},
    OpsRel st (xs ++ [x]) ys → ∃ ys0 y, ys = ys0 ++ [y] ∧ OpsRel st xs ys0 ∧ OpRel st x y
  | [], x, ys, h => by
    obtain ⟨b, bs, rfl, h1, h2⟩ := opsRel_cons h
    rw [opsRel_nil h2]; exact ⟨[], b, rfl, trivial, h1⟩
  | a :: as, x, ys, h => by
    obtain ⟨b, bs, rfl, h1, h2⟩ := opsRel_cons h
    obtain ⟨ys0, y, rfl, h3, h4⟩ := opsRel_snoc h2
    exact ⟨b :: ys0, y, rfl, ⟨h1, h3⟩, h4⟩

theorem mapLastI_spec (a : PinAccI) (f : PinOpI → PinOpI) (b : PinAccI) (h : a.mapLast f = some b) :
    ∃ init o, a.ops = init ++ [o] ∧ b = { a with ops := init ++ [f o] } := by
  unfold PinAccI.mapLast at h
  split at h
  · cases h
  · rename_i o rest he
    simp only [Option.some.injEq] at h; subst h
    refine ⟨rest.reverse, o, ?_, by simp⟩
    have := congrArg List.reverse he; simpa using this

theorem mapLast_of (a : PinAcc) (f : PinOp → PinOp) (init : List PinOp) (o : PinOp) (he : a.ops = init ++ [o]) :
    a.mapLast f = some { a with ops := init ++ [f o] } := by
  unfold PinAcc.mapLast; rw [he]; simp

theorem accRel_mapLast {st : EStore} {a : PinAccI} {a' : PinAcc} (h : AccRel st a a') {f : PinOpI → PinOpI}
    {f' : PinOp → PinOp} (hf : ∀ o o', OpRel st o o' → OpRel st (f o) (f' o')) {b : PinAccI}
    (hb : a.mapLast f = some b) : ∃ b', a'.mapLast f' = some b' ∧ AccRel st b b' := by
  obtain ⟨init, o, he, rfl⟩ := mapLastI_spec a f b hb
  obtain ⟨ht, hops⟩ := h
  rw [he] at hops
  obtain ⟨ys0, y, hy, h1, h2⟩ := opsRel_snoc hops
  exact ⟨_, mapLast_of a' f' ys0 y hy, ht, opsRel_append h1 (hf o y h2)⟩

/-- **The handles denote the decoded sets.** -/
theorem decodePinsGoI_rel (st : EStore) : ∀ (ds : List IDeclaration) (dsP : List Declaration)
    (done : List INatOpPinSet) (done' : List NatOpPinSet) (cur : Option PinAccI) (cur' : Option PinAcc)
    (r : List INatOpPinSet), denoteDecls st ds = some dsP → PinsDenote st done done' → OptRel st cur cur' →
    decodePinsGoI st done cur ds = some r → ∃ r', decodePinsGo done' cur' dsP = some r' ∧ PinsDenote st r r'
  | [], dsP, done, done', cur, cur', r, hd, hdn, hc, h => by
    simp only [denoteDecls, Option.some.injEq] at hd; subst hd
    simp only [decodePinsGoI] at h
    cases cur with
    | none =>
      cases cur' with
      | none => simp only [Option.some.injEq] at h; subst h; exact ⟨done', rfl, hdn⟩
      | some _ => exact hc.elim
    | some a =>
      cases cur' with
      | none => exact hc.elim
      | some a' =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨x', hx', hxd⟩ := finish_rel st a a' hc x hx
        exact ⟨done' ++ [x'], by simp [decodePinsGo, hx'], pinsDenote_append st _ _ _ _ hdn hxd⟩
  | d :: ds, dsP, done, done', cur, cur', r, hd, hdn, hc, h => by
    simp only [denoteDecls] at hd
    split at hd
    · rename_i d' ds' hd1 hd2
      simp only [Option.some.injEq] at hd; subst hd
      simp only [decodePinsGoI] at h
      rcases hrole : pinRoleI st d with _ | ⟨rl, lps, ty⟩
      · rw [hrole] at h; cases h
      rw [hrole] at h
      obtain ⟨lps', ty', hrole', hlps, hty⟩ := pinRole_rel st d d' hd1 rl lps ty hrole
      simp only [decodePinsGo, hrole']
      split at h
      · -- tc
        rename_i ty0 he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hl' := denoteNList_nil hlps; subst hl'
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨s, hs, h⟩ := h
        unfold tcString at hs
        rw [hty] at hs
        split at hs
        · rename_i s0 he2
          simp only [Option.some.injEq] at hs he2; subst hs; subst he2
          cases cur with
          | none =>
            cases cur' with
            | none =>
              simp only
              exact decodePinsGoI_rel st ds ds' done done' (some { toolchain := s0 }) (some { toolchain := s0 }) r hd2
                hdn (show AccRel st _ _ from ⟨rfl, trivial⟩) h
            | some _ => exact hc.elim
          | some a =>
            cases cur' with
            | none => exact hc.elim
            | some a' =>
              simp only [Option.bind_eq_some_iff] at h
              obtain ⟨x, hx, h⟩ := h
              obtain ⟨x', hx', hxd⟩ := finish_rel st a a' hc x hx
              simp only [hx', Option.bind_some]
              exact decodePinsGoI_rel st ds ds' _ _ (some { toolchain := s0 }) (some { toolchain := s0 }) r hd2
                (pinsDenote_append st _ _ _ _ hdn hxd) (show AccRel st _ _ from ⟨rfl, trivial⟩) h
        · cases hs
      · -- pin
        rename_i ty0 he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hl' := denoteNList_nil hlps; subst hl'
        simp only
        cases cur with
        | none => cases h
        | some a =>
          cases cur' with
          | none => exact hc.elim
          | some a' =>
            simp only [Option.bind_some] at h ⊢
            exact decodePinsGoI_rel st ds ds' done done' (some { a with ops := a.ops ++ [{ pin := ty }] })
              (some { a' with ops := a'.ops ++ [{ pin := ty' }] }) r hd2 hdn
              (show AccRel st _ _ from ⟨hc.1, opsRel_append hc.2 (show OpRel st _ _ from ⟨hty, rfl, trivial⟩)⟩) h
      · -- proof
        rename_i ty0 he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hl' := denoteNList_nil hlps; subst hl'
        simp only
        cases cur with
        | none => cases h
        | some a =>
          cases cur' with
          | none => exact hc.elim
          | some a' =>
            simp only [Option.bind_some, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨b, hb, h⟩ := h
            obtain ⟨b', hb', hbr⟩ := accRel_mapLast hc (f := fun o => { o with proofs := o.proofs ++ [ty] })
              (f' := fun o => { o with proofs := o.proofs ++ [ty'] })
              (fun o o' ho => ⟨ho.1, denoteEList_append st _ _ _ _ ho.2.1 hty, ho.2.2⟩) hb
            obtain ⟨r', h1, h2⟩ := decodePinsGoI_rel st ds ds' done done' (some b) (some b') r hd2 hdn hbr h
            exact ⟨r', ⟨b', hb', h1⟩, h2⟩
      · -- tpin
        rename_i n ty0 he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨n', hl', hn⟩ := denoteNList_one hlps; subst hl'
        simp only
        cases cur with
        | none => cases h
        | some a =>
          cases cur' with
          | none => exact hc.elim
          | some a' =>
            simp only [Option.bind_some, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨b, hb, h⟩ := h
            obtain ⟨b', hb', hbr⟩ := accRel_mapLast hc (f := fun o => { o with typePins := o.typePins ++ [(n, ty)] })
              (f' := fun o => { o with typePins := o.typePins ++ [(n', ty')] })
              (fun o o' ho => ⟨ho.1, ho.2.1, typePinsDenote_append st _ _ _ _ ho.2.2 hn hty⟩) hb
            obtain ⟨r', h1, h2⟩ := decodePinsGoI_rel st ds ds' done done' (some b) (some b') r hd2 hdn hbr h
            exact ⟨r', ⟨b', hb', h1⟩, h2⟩
      · cases h
    · cases hd

theorem decodePinsI_denote (st : EStore) (ds : List IDeclaration) (dsP : List Declaration)
    (hd : denoteDecls st ds = some dsP) (ips : List INatOpPinSet) (h : decodePinsI st ds = some ips) :
    ∃ ps, decodePins dsP = some ps ∧ PinsDenote st ips ps :=
  decodePinsGoI_rel st ds dsP [] [] none none ips hd trivial trivial h

end ConPanqueque.Prelude
