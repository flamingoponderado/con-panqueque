import ConPanqueque.Lift.Trial.IotaLvl

/-!
# Trial: the parameter names of a constant are stored

**`names_wp`**: `ll_mk` on a list of name ids gives a list `p` of the level store that stands for these names (`NmL`); everything the store said stays, for every
list of names already known.  The model's store gives the list a value of its own; this takes a name that no id has (`NameRoom`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ld32_congr align8_toNat addK)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Level)
open NM.L2 (State Atoms)

variable {σ : Type}

/-- There are names enough that no id has. -/
def NameRoom (a : Atoms) : Prop := ∀ L : List Name, ∃ p, p ∉ L ∧ ∀ i, a.name i ≠ p

theorem NameRoom.ext {a a' : Atoms} (h : NameRoom a) (hx : a.Ext a') : NameRoom a' := fun L => by
  obtain ⟨p, h1, h2⟩ := h L
  exact ⟨p, h1, fun i => by rw [hx.name]; exact h2 i⟩

/-- A value for a new list of `n + 1` names. -/
theorem NameRoom.val {a : Atoms} (h : NameRoom a) (n : Nat) : ∃ p, (∀ i, a.name i ≠ p) ∧ ∀ j, j < a.nls → a.lvls j ≠ List.replicate (n + 1) (.param p) := by
  obtain ⟨p, h1, h2⟩ := h ((List.range a.nls).filterMap fun j => match a.lvls j with | .param q :: _ => some q | _ => none)
  refine ⟨p, h2, fun j hj e => h1 (List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)⟩
  rw [e, List.replicate_succ]

/-- The store may also say that `p` is the list `ps`. -/
def _root_.ConPanqueque.Lift.SPar.add (S : SPar) (p : Nat) (ps : List Name) (F : W → W) : SPar := ⟨fun q qs => S q qs ∨ (q = p ∧ qs = ps), S.keep, F⟩

/-- The atoms after a list of names is stored: at most one more list. -/
structure MoreLs (a a' : Atoms) : Prop where
  ext : a.Ext a'
  nl : a'.nl = a.nl
  nin : a'.nin = a.nin
  inst : a'.inst = a.inst
  lvl : a'.lvl = a.lvl
  lit : a'.lit = a.lit
  litR : a'.litR = a.litR
  inj : a.Inj → a'.Inj

theorem names_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {S : SPar} {s : St σ} {a : Atoms} (hS : RepsN C S s.mem a) (hf : DropOk s.ffi relName)
    (hroom : NameRoom a) {p : W} {xs : List Nat} (hp : ArgsAt C s.mem p (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 28) (hlen : xs.length < 2 ^ 28)
    (p1 : 94489280512 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712 ∨ (171798691840 ≤ p.toNat ∧ p.toNat + 4 * xs.length ≤ 335007449088)) :
    wp (Nm.l_ll_mk C p (nw xs.length) 1) (fun w s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ LlOwn q → s'.mem q = s.mem q) ∧
      ∃ j a', w = nw j ∧ j < 2 ^ 26 ∧ MoreLs a a' ∧ ∀ F, RepsN C (S.add j (xs.map a.name) F) s'.mem a') X s := by
  have hr : Reps C s.mem a := hS.1
  obtain ⟨r1, P1, hP1, h26, R1, R2⟩ := hr.ls
  by_cases h0 : xs = []
  · subst h0
    unfold Nm.l_ll_mk
    show wp (Nm.s_ll_mk C _ _ _).1 _ _ _
    dsimp only [Nm.s_ll_mk]
    refine wp_ite (fun _ => wp_pure ⟨SameF.refl _, fun _ _ => rfl, 0, a, rfl, by decide, ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fun F => ⟨hr, fun p ps q => ?_, hS.2.2⟩⟩) fun q => absurd rfl q
    rcases q with q | ⟨rfl, rfl⟩
    · exact hS.2.1 p ps q
    · exact ⟨R1.pos, .inl ⟨rfl, rfl⟩⟩
  have hl0 : 0 < xs.length := List.length_pos_iff.mpr h0
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n + 1 := ⟨xs.length - 1, by omega⟩
  obtain ⟨q0, u1, u2⟩ := hroom.val n
  have hden : LsDen a (List.replicate xs.length (.param q0)) ⟨true, xs, P1⟩ := .inr ⟨rfl, q0, u1, h0, rfl⟩
  refine (ll_mk_wpN (nmf := true) hD hX R1 h26 hr.lv hf hp hl0 hlen (fun x hx => by have := hxs x hx; omega) ⟨p1, p2⟩ hden
    (fun _ => by rw [hn]; exact u2)).imp ?_ fun _ _ _ x => x
  rintro w s5 ⟨hf5, hfr5, hor⟩
  have lv5 : LvRep C s5.mem a := hr.lv.frame hD fun q c => hfr5 q fun d => c.sep.1 d.ls
  have ml5 : MemL C s5.mem a := hr.ml.frame hD (.refl _) fun q c => hfr5 q fun d => (LiT.sep c).1 d.ls
  have mls5 : MemLs C s5.mem a := hr.mls.frame hD (.refl _) fun q c => hfr5 q fun d => LsT.sep c d.ls
  have lt : ∀ a', a'.lit = a.lit → a'.litR = a.litR → Lit.LitRep C S.keep s5.mem a' := fun a' h1 h2 =>
    hS.2.2.frame hD.reg h1 h2 fun q c => hfr5 q fun d => LvA.nlt (.inr (.inl d.ls)) c
  rcases hor with ⟨j, hj, hj1, hj2, rfl, L5⟩ | ⟨hno, rfl, r', P', hP', hr', h26'', ⟨w1, w2⟩, L5⟩
  · refine ⟨hf5, hfr5, j, a, rfl, by omega, ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fun F => ⟨⟨lv5, ⟨r1, P1, hP1, h26, L5, R2.move (.refl _) rfl (fun _ _ => rfl) hfr5⟩, ml5, mls5,
      hr.mi.frame hD hr.ls.nin rfl (Nat.le_refl _) fun q c => hfr5 q c.nll⟩, fun p ps q => ?_, lt _ rfl rfl⟩⟩
    rcases q with q | ⟨rfl, rfl⟩
    · exact (hS.2.1 p ps q).move h26 R1 L5 (.refl _) fun _ _ => rfl
    · refine ⟨hj, .inr ⟨Nat.pos_of_ne_zero fun e => ?_, r1 p, L5.rows p hj, Nat.le_trans (L5.room p hj) L5.cap.2, hj1, by rw [hj2]; exact hxs, by rw [hj2]⟩⟩
      subst e; rw [R1.r0.1] at hj1; exact absurd hj1 (by decide)
  · have hx := pushLs_ext a (List.replicate xs.length (.param q0))
    have hrow := L5.rows a.nls (Nat.lt_succ_self _)
    refine ⟨hf5, hfr5, a.nls, pushLs a (List.replicate xs.length (.param q0)), rfl, by omega, ⟨hx, rfl, rfl, rfl, rfl, rfl, rfl, fun hi => ⟨hi.lvl, L5.inj, hi.inst, hi.name, hi.lit⟩⟩, fun F => ⟨⟨lv5.push _,
      ⟨r', P', hP', h26'', L5, R2.move hx rfl hr' hfr5⟩, ml5.frame hD hx fun _ _ => rfl, mls5.frame hD hx fun _ _ => rfl,
      hr.mi.frame hD hr.ls.nin rfl hx.nls fun q c => hfr5 q c.nll⟩, fun p ps q => ?_, lt _ rfl rfl⟩⟩
    rcases q with q | ⟨rfl, rfl⟩
    · exact (hS.2.1 p ps q).move h26 R1 L5 hx hr'
    · have hj : a.nls < (pushLs a (List.replicate xs.length (.param q0))).nls := Nat.lt_succ_self _
      exact ⟨hj, .inr ⟨R1.pos, r' a.nls, hrow, Nat.le_trans (L5.room _ hj) L5.cap.2, w1, by rw [w2]; exact hxs, by rw [w2]; rfl⟩⟩
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.names_wp
