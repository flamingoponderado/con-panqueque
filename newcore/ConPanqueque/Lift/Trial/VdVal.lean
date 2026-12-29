import ConPanqueque.Lift.Trial.VdRun
import ConPanqueque.Lift.Trial.VInd

/-!
# Trial: the checks of a block are con-leche's

**`VdOk.valid`**: what `ind_validate` has checked makes `validateIndF` accept the block, with the constructors in the order in which the program keeps them.  **`VdOk.block`**: the block is then built.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche ConLeche.Frontend

/-! ### Lists -/

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} {g : α → β} : ∀ {l : List α}, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (List.mem_cons_self ..), mapM_ok (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hi => by
    rw [List.map_cons]
    have h := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_on h.2 fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h.1 (by rw [hi a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) e.symm]; exact hb)

/-- `n` different numbers below `n` are all of them. -/
theorem nodup_all {n : Nat} {l : List Nat} (h : l.Nodup) (hb : ∀ k ∈ l, k < n) (hl : l.length = n) {k : Nat} (hk : k < n) : k ∈ l := Decidable.byContradiction fun c => by
  have := nodup_le n (k :: l) (List.nodup_cons.mpr ⟨c, h⟩) fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact hb x hx
  rw [List.length_cons] at this; omega

/-- The map of the constructors' names. -/
theorem fold_get : ∀ (l : List Name) (m : Std.HashMap Name Nat) (a : Nat), l.Nodup →
    (∀ j (h : j < l.length), (l.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) (m, a)).1[l[j]]? = some (a + j)) ∧
    ∀ n, n ∉ l → (l.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) (m, a)).1[n]? = m[n]?
  | [], _, _, _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | b :: l, m, a, h => by
    have h := List.nodup_cons.mp h
    obtain ⟨i1, i2⟩ := fold_get l (m.insert b a) (a + 1) h.2
    refine ⟨fun j hj => ?_, fun n hn => ?_⟩
    · cases j with
      | zero => rw [List.foldl_cons, List.getElem_cons_zero, i2 b h.1]; simp
      | succ j => rw [List.foldl_cons, List.getElem_cons_succ, i1 j (Nat.lt_of_succ_lt_succ hj)]; congr 1; omega
    · rw [List.foldl_cons, i2 n fun c => hn (List.mem_cons_of_mem _ c), Std.HashMap.getElem?_insert]
      exact ite_eq_right fun c => hn (by rw [← LawfulBEq.eq_of_beq c]; exact List.mem_cons_self ..)

theorem ctorAt'_get {cts : List IndCtorRec} {f : IndCtorRec → Name} (hn : (cts.map f).Nodup) {k : Nat} (hk : k < cts.length) : ctorAt' (cts.map f) cts (f cts[k]) = some cts[k] := by
  have := (fold_get (cts.map f) {} 0 hn).1 k (by rw [List.length_map]; exact hk)
  rw [List.getElem_map] at this
  unfold ctorAt'
  rw [this]; simp [hk]

/-! ### What the words mean -/

/-- **What names and expressions mean**, and what the called functions tell of them. -/
structure MnK (C : Ctx) (m0 : W → W) (Ex : Nat → W → Prop) (nm : Nat → M Name) (ex : Nat → M Expr) (g : W → Name) (pi : Nat → Nat) (so : Nat → Option Nat) (rn : Nat → Option W) : Prop where
  nmv : ∀ u w, NidR C m0 u w → nm u = .ok (g w)
  inj : ∀ w w' : W, w.toNat < 134217728 → w'.toNat < 134217728 → g w = g w' → w = w'
  b : ∀ u w, NidR C m0 u w → w.toNat < 134217728
  exv : ∀ i w, Ex i w → ∃ t, ex i = .ok t ∧ pi i = indPiTeleLen t ∧ so i = t.piSortTeleLen?
  rnv : ∀ u w T, NidR C m0 u w → g w = .str T "rec" → ∃ v, rn u = some v ∧ v.toNat < 134217728 ∧ g v = T

/-- A value, whatever it is where there is none. -/
def oval {α : Type} (d : α) : M α → α
  | .ok a => a
  | _ => d

section
variable {σ : Type} {C : Ctx} {F : W → Prop} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {D : RdB} {s0 x s1 : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W} {nm : Nat → M Name} {lv : Nat → M Level} {ex : Nat → M Expr} {g : W → Name} {npd : Nat} {kss : List (List Nat)}

/-- The name of a number of the stream. -/
def gn (nm : Nat → M Name) (u : Nat) : Name := oval .anonymous (nm u)
/-- The expression of a number of the stream. -/
def ge (ex : Nat → M Expr) (i : Nat) : Expr := oval (.bvar 0) (ex i)

theorem MnK.gn (M : MnK C s.mem Ex nm ex g pi so rn) {u : Nat} {w : W} (h : NidR C s.mem u w) : nm u = .ok (gn nm u) ∧ Txt.gn nm u = g w := by
  unfold Txt.gn; rw [M.nmv u w h]; exact ⟨rfl, rfl⟩

theorem MnK.ge (M : MnK C s.mem Ex nm ex g pi so rn) {i : Nat} {w : W} (h : Ex i w) : ex i = .ok (ge ex i) ∧ pi i = indPiTeleLen (Txt.ge ex i) ∧ so i = (Txt.ge ex i).piSortTeleLen? := by
  obtain ⟨t, e1, e2, e3⟩ := M.exv i w h
  unfold Txt.ge; rw [e1]; exact ⟨rfl, e2, e3⟩

theorem MnK.same (M : MnK C s.mem Ex nm ex g pi so rn) {u v : Nat} (h : SameN C s.mem u v) : Txt.gn nm u = Txt.gn nm v := by
  obtain ⟨w, a, b⟩ := h; rw [(M.gn a).2, (M.gn b).2]

theorem LsR.gns (M : MnK C s.mem Ex nm ex g pi so rn) {m : W → W} {pl o : Nat} {us : List Nat} (h : LsR C s.mem m pl o us) : us.mapM nm = .ok (us.map (gn nm)) := mapM_ok fun u hu => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨w, -, a⟩ := h.get hj
  exact (M.gn a).1

/-- The record of number `k`, for an ordered list. -/
def ordR (nm : Nat → M Name) (D : RdB) (hk : ∀ q ∈ ordK kss, q.1 < D.cts.length ∧ q.2 < D.tys.length) : List (IndCtorRec × Name) :=
  (ordK kss).pmap (fun q (h : q.1 < D.cts.length ∧ q.2 < D.tys.length) => ((D.cts[q.1]'h.1), gn nm (D.tys[q.2]'h.2).cv.name)) hk

theorem VdOk.bnd (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) : ∀ q ∈ ordK kss, q.1 < D.cts.length ∧ q.2 < D.tys.length := fun q hq => by
  obtain ⟨o, ho, rfl⟩ := List.getElem_of_mem hq
  have e : ordK kss ++ ([] : List Nat).map (·, kss.length) = ordK kss := List.append_nil _
  have := hv.vi.oc
  rw [e] at this
  obtain ⟨a, b, -⟩ := this o ho _ _ rfl
  exact ⟨a, b⟩

/-- **con-leche accepts what the checks have accepted.** -/
theorem VdOk.valid (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (M : MnK C s.mem Ex nm ex g pi so rn) :
    validateIndF nm lv ex D.tys D.cts D.rcs = .ok (.inr (ordR nm D hv.bnd, npd)) := by
  have V := hv.vi
  have hnd : kss.flatten.Nodup := by have := V.nd; rwa [List.append_nil] at this
  have hbd : ∀ k ∈ kss.flatten, k < D.cts.length := fun k hk => V.bd k (by rw [List.append_nil]; exact hk)
  -- the names and types of the types
  have tN : ∀ i (hi : i < D.tys.length), ∃ w, NidR C s.mem D.tys[i].cv.name w := fun i hi => by
    obtain ⟨f, _, _, _, _, tf, -⟩ := V.vs.ty h hi; exact ⟨_, tf.nm⟩
  have tT : ∀ i (hi : i < D.tys.length), ∃ w, Ex D.tys[i].cv.type w := fun i hi => by
    obtain ⟨f, _, _, _, _, tf, -⟩ := V.vs.ty h hi; exact ⟨_, tf.ty⟩
  have cN : ∀ k (hk : k < D.cts.length), ∃ w, NidR C s.mem D.cts[k].cv.name w := fun k hk => by
    obtain ⟨f, _, _, cf, -⟩ := V.ro k hk; exact ⟨_, cf.nm⟩
  have h1 : D.tys.mapM (fun t => nm t.cv.name) = .ok (D.tys.map fun t => gn nm t.cv.name) := mapM_ok fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; obtain ⟨w, a⟩ := tN i hi; exact (M.gn a).1
  have h2 : D.tys.mapM (fun t => ex t.cv.type) = .ok (D.tys.map fun t => ge ex t.cv.type) := mapM_ok fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; obtain ⟨w, a⟩ := tT i hi; exact (M.ge a).1
  have h3 : D.tys.mapM (fun t => t.ctors.mapM nm) = .ok (D.tys.map fun t => t.ctors.map (gn nm)) := mapM_ok fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; obtain ⟨f, _, _, _, _, tf, -, l, -⟩ := V.vs.ty h hi; exact l.gns M
  have h4 : D.cts.mapM (fun c => nm c.cv.name) = .ok (D.cts.map fun c => gn nm c.cv.name) := mapM_ok fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; obtain ⟨w, a⟩ := cN i hi; exact (M.gn a).1
  -- the `all` lists
  have all1 : ∀ us : List Nat, AllOk C s.mem D.tys us → us.mapM nm = .ok (D.tys.map fun t => gn nm t.cv.name) := fun us ⟨a1, a2⟩ => by
    rw [mapM_ok (g := gn nm) fun u hu => ?_]
    · congr 1
      refine List.ext_getElem (by simp [a1]) fun j j1 j2 => ?_
      rw [List.getElem_map, List.getElem_map]
      exact M.same (a2 j (by simpa using j1) (by simpa using j2))
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨w, a, -⟩ := a2 j hj (by omega)
      exact (M.gn a).1
  have ha : allMismatchF nm (D.tys.map fun t => gn nm t.cv.name) D.tys D.rcs = .ok none := allMismatch_ok
    (fun t ht => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact all1 _ (hv.al i hi))
    fun t ht => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact all1 _ (hv.ar i hi)
  -- the constructors' names
  have cs1 : ∀ i (hi : i < kss.length) (hi' : i < D.tys.length) j (hj : j < kss[i].length), ∃ (hj' : j < D.tys[i].ctors.length) (hk : kss[i][j] < D.cts.length), gn nm D.tys[i].ctors[j] = gn nm D.cts[kss[i][j]].cv.name := fun i hi hi' j hj => by
    obtain ⟨p1, p2, p3, -⟩ := ((V.dn i hi hi').2 j hj).ex
    exact ⟨p1, p2, M.same p3⟩
  have flen : kss.flatten.length = D.cts.length := by
    rw [List.length_flatten, ← hv.su]
    congr 1
    refine List.ext_getElem (by simp [hv.len]) fun i i1 i2 => ?_
    rw [List.getElem_map, List.getElem_map]
    exact (V.dn i (by simpa using i1) (by simpa using i2)).1
  -- different records have different names
  have inj : ∀ k (hk : k < D.cts.length) k' (hk' : k' < D.cts.length), gn nm D.cts[k].cv.name = gn nm D.cts[k'].cv.name → k = k' := by
    have mark : ∀ k (hk : k < D.cts.length), ∃ w, NidR C s.mem D.cts[k].cv.name w ∧ ld32 C s1.mem (294205259776 + w <<< (2 : Nat)) = some (nw k) := fun k hk => by
      obtain ⟨ks, a1, a2⟩ := List.mem_flatten.mp (nodup_all hnd hbd flen hk)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem a1
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem a2
      obtain ⟨_, _, ⟨w, b1, b2⟩, -, -, -, w', b3, b4⟩ := ((V.dn i hi (by have := V.le; omega)).2 j hj).ex
      obtain rfl := b1.eq b3
      simp only [e] at b2 b4
      exact ⟨w, b2, b4⟩
    intro k hk k' hk' e
    obtain ⟨w, a1, a2⟩ := mark k hk
    obtain ⟨w', b1, b2⟩ := mark k' hk'
    rw [(M.gn a1).2, (M.gn b1).2] at e
    obtain rfl := M.inj _ _ (M.b _ _ a1) (M.b _ _ b1) e
    have := h.ncl
    exact nw_inj (by omega) (by omega) (Option.some.inj (a2.symm.trans b2))
  have cnn : (D.cts.map fun c => gn nm c.cv.name).Nodup := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij e => ?_
    rw [List.getElem_map, List.getElem_map] at e
    exact absurd (inj _ _ _ _ e) (by omega)
  have lst : (D.tys.map fun t => t.ctors.map (gn nm)) = kss.map (·.map fun k => (D.cts[k]?.map fun c => gn nm c.cv.name).getD .anonymous) := by
    refine List.ext_getElem (by simp [hv.len]) fun i i1 i2 => ?_
    have i1 : i < D.tys.length := by simpa using i1
    have i2 : i < kss.length := by simpa using i2
    rw [List.getElem_map, List.getElem_map]
    refine List.ext_getElem (by simp [(V.dn i i2 i1).1]) fun j j1 j2 => ?_
    have j2 : j < kss[i].length := by simpa using j2
    obtain ⟨p1, p2, p3⟩ := cs1 i i2 i1 j j2
    rw [List.getElem_map, List.getElem_map, p3, List.getElem?_eq_getElem p2]; rfl
  have hn : (D.tys.map fun t => t.ctors.map (gn nm)).flatten.Nodup := by
    rw [lst, ← List.map_flatten]
    refine nodup_map_on hnd fun a ha b hb e => ?_
    rw [List.getElem?_eq_getElem (hbd a ha), List.getElem?_eq_getElem (hbd b hb)] at e
    exact inj _ _ _ _ e
  have hl : (D.tys.map fun t => t.ctors.map (gn nm)).flatten.length = D.cts.length := by rw [lst, ← List.map_flatten, List.length_map, flen]
  -- the block's order
  let c0 : IndCtorRec := ⟨⟨0, [], 0⟩, false, 0, 0, none, none⟩
  let t0 : Name := .anonymous
  let cs : List (Name × List IndCtorRec) := kss.zipIdx.map fun q => ((D.tys[q.2]?.map fun t => gn nm t.cv.name).getD t0, q.1.map fun k => D.cts[k]?.getD c0)
  have ecs : ordC cs = ordR nm D hv.bnd := by
    have e : ordC cs = (ordK kss).map fun q => (D.cts[q.1]?.getD c0, (D.tys[q.2]?.map fun t => gn nm t.cv.name).getD t0) := by
      show (kss.zipIdx.map _).flatMap _ = (kss.zipIdx.flatMap _).map _
      rw [List.flatMap_map, List.map_flatMap]
      congr 1; funext q; simp [List.map_map, Function.comp_def]
    rw [e, ordR]
    refine List.ext_getElem (by simp) fun i i1 i2 => ?_
    rw [List.getElem_map, List.getElem_pmap]
    obtain ⟨b1, b2⟩ := hv.bnd _ (List.getElem_mem (by simpa using i1 : i < (ordK kss).length))
    rw [List.getElem?_eq_getElem b1, List.getElem?_eq_getElem b2]; rfl
  have lcs : cs.length = kss.length := by simp [cs]
  have olen : (ordC cs).length = D.cts.length := by
    rw [ecs, ordR, List.length_pmap, ← flen, ← ordK_fst, List.length_map]
  rw [← ecs]
  refine validateIndF_ok (tyN := D.tys.map fun t => gn nm t.cv.name) (tyT := D.tys.map fun t => ge ex t.cv.type) (listed := D.tys.map fun t => t.ctors.map (gn nm)) (cn := D.cts.map fun c => gn nm c.cv.name)
    ?_ hv.fl hv.hd ?_ h1 ha h2 h3 h4 hn hl (by simp [lcs, hv.len]) ?_ ?_
  · rw [List.any_eq_false]; intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    rw [hv.un i hi]; decide
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact hv.np i hi
  · intro i hi hi'
    have i1 : i < kss.length := by rw [← lcs]; exact hi
    have i2 : i < D.tys.length := by rw [← hv.len]; exact i1
    have ec : cs[i] = (gn nm D.tys[i].cv.name, kss[i].map fun k => D.cts[k]?.getD c0) := by
      simp [cs, i2]
    have ez : ((D.tys.map fun t => gn nm t.cv.name).zip (D.tys.map fun t => t.ctors.map (gn nm)))[i] = (gn nm D.tys[i].cv.name, D.tys[i].ctors.map (gn nm)) := by
      rw [List.getElem_zip, List.getElem_map, List.getElem_map]
    simp only [ec, ez]
    refine ⟨trivial, by simp [(V.dn i i1 i2).1], fun j j1 j2 => ?_⟩
    have j2 : j < kss[i].length := by simpa using j2
    obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := ((V.dn i i1 i2).2 j j2).ex
    have ek : (kss[i].map fun k => D.cts[k]?.getD c0)[j]'(by simpa using j2) = D.cts[kss[i][j]] := by
      rw [List.getElem_map, List.getElem?_eq_getElem p2]; rfl
    simp only [ek]
    rw [List.getElem_map, M.same p3]
    refine ⟨ctorAt'_get cnn p2, p4, fun iw e => ?_, ?_⟩
    · obtain ⟨w, a, b⟩ := p5 iw e
      rw [(M.gn a).1, (M.gn a).2, (M.gn b).2]
    · obtain ⟨f, _, _, cf, -⟩ := V.ro _ p2
      obtain ⟨a1, a2, -⟩ := M.ge cf.ty
      exact ⟨_, a1, p6.trans a2⟩
  · intro hnn r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨q1, q2, q3, q4⟩ := hv.rc (fun k hk => by
      have := List.any_eq_false.mp hnn _ (List.getElem_mem hk)
      simpa using this) i hi
    obtain ⟨f, _, _, _, _, rf, -⟩ := V.vs.rc h hi
    refine ⟨q1, q2, q3.trans olen.symm, g (f 0), M.nmv _ _ rf.nm, fun T e xx hx e1 m e2 => ?_⟩
    obtain ⟨v, v1, v2, v3⟩ := M.rnv _ _ T rf.nm e
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < D.tys.length := by simpa using hj
    rw [List.getElem_zip, List.getElem_map, List.getElem_map] at e1 e2
    obtain ⟨w, a⟩ := tN j hj'
    obtain ⟨w', a'⟩ := tT j hj'
    rw [(M.gn a).2, ← v3] at e1
    obtain rfl := M.inj _ _ (M.b _ _ a) v2 e1
    exact q4 _ v1 j hj' a m ((M.ge a').2.2.trans e2)

theorem cvOf_ok (M : MnK C s.mem Ex nm ex g pi so rn) {cv : CVRec} {w w' : W} (a : NidR C s.mem cv.name w) (b : Ex cv.type w') {m : W → W} {pl o : Nat} (l : LsR C s.mem m pl o cv.levelParams) :
    cvOfF nm lv ex cv = .ok ⟨gn nm cv.name, cv.levelParams.map (gn nm), ge ex cv.type⟩ := by
  unfold cvOfF; rw [(M.gn a).1, (M.ge b).1, l.gns M]; rfl

/-- The constants of the block. -/
def blkC (nm : Nat → M Name) (ex : Nat → M Expr) (tys : List IndTypeRec) (cts : List (IndCtorRec × Name)) (rcs : List IndRecRec) : List ConstantInfo :=
  let cv := fun (c : CVRec) => (⟨gn nm c.name, c.levelParams.map (gn nm), ge ex c.type⟩ : ConstantVal)
  tys.map (fun t => .indInfo (cv t.cv) { flags := t.flags }) ++ cts.map (fun c => .ctorInfo (cv c.1.cv) c.1.numParams c.1.numFields c.2) ++
    rcs.map fun r => .recInfo (cv r.cv) (r.numParams + r.numMotives + r.numMinors + r.numIndices) (r.numParams + r.numMotives + r.numMinors) r.k (r.rules.map fun u => .mk (gn nm u.ctor) u.nfields .plain (ge ex u.rhs))

/-- **con-leche builds the block.** -/
theorem VdOk.block (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (M : MnK C s.mem Ex nm ex g pi so rn) :
    declOfF nm lv ex (.ind D.tys D.cts D.rcs) = .ok (.inl (.indDecl (blkC nm ex D.tys (ordR nm D hv.bnd) D.rcs) npd)) := by
  have V := hv.vi
  have e1 : (D.tys.mapM fun t => do pure (ConstantInfo.indInfo (← cvOfF nm lv ex t.cv) { flags := t.flags })) = Except.ok (ε := _) (D.tys.map fun t => ConstantInfo.indInfo ⟨gn nm t.cv.name, t.cv.levelParams.map (gn nm), ge ex t.cv.type⟩ { flags := t.flags }) := mapM_ok fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨f, _, _, _, _, tf, l, -⟩ := V.vs.ty h hi
    rw [cvOf_ok M tf.nm tf.ty l]; rfl
  have e2 : ((ordR nm D hv.bnd).mapM fun (c : IndCtorRec × Name) => do pure (ConstantInfo.ctorInfo (← cvOfF nm lv ex c.1.cv) c.1.numParams c.1.numFields c.2)) = Except.ok (ε := _) ((ordR nm D hv.bnd).map fun c => ConstantInfo.ctorInfo ⟨gn nm c.1.cv.name, c.1.cv.levelParams.map (gn nm), ge ex c.1.cv.type⟩ c.1.numParams c.1.numFields c.2) := mapM_ok fun t ht => by
    obtain ⟨q, hq, rfl⟩ := List.mem_pmap.mp ht
    obtain ⟨f, _, _, tf, l⟩ := V.ro q.1 (hv.bnd q hq).1
    rw [cvOf_ok M tf.nm tf.ty l]; rfl
  have e3 : (D.rcs.mapM fun r => do
      let rules ← r.rules.mapM (ruleOfF nm lv ex)
      pure (ConstantInfo.recInfo (← cvOfF nm lv ex r.cv) (r.numParams + r.numMotives + r.numMinors + r.numIndices) (r.numParams + r.numMotives + r.numMinors) r.k rules)) = Except.ok (ε := _) (D.rcs.map fun r => ConstantInfo.recInfo ⟨gn nm r.cv.name, r.cv.levelParams.map (gn nm), ge ex r.cv.type⟩ (r.numParams + r.numMotives + r.numMinors + r.numIndices) (r.numParams + r.numMotives + r.numMinors) r.k (r.rules.map fun u => .mk (gn nm u.ctor) u.nfields .plain (ge ex u.rhs))) := mapM_ok fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨f, _, _, _, _, rf, l, -, -, ru⟩ := V.vs.rc h hi
    rw [cvOf_ok M rf.nm rf.ty l, mapM_ok (g := fun u : RuleRec => RecRule.mk (gn nm u.ctor) u.nfields .plain (ge ex u.rhs)) fun u hu => ?_]
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨w, -, a, -⟩ := (ru j hj).nm
      obtain ⟨w', -, b⟩ := (ru j hj).rh
      unfold ruleOfF; rw [(M.gn a).1, (M.ge b).1]; rfl
  unfold declOfF
  try dsimp only
  rw [hv.valid h M]
  show (do let r ← indBlockOfF nm lv ex D.tys (ordR nm D hv.bnd) D.rcs npd; pure (Sum.inl r)) = _
  unfold indBlockOfF
  rw [e1, e2, e3]; rfl
end
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.VdOk.block
