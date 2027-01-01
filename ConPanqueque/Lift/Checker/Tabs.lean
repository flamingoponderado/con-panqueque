import ConPanqueque.Lift.Checker.CvTie
import ConPanqueque.Lift.Checker.MTab

/-!
# the tables of the engine, together

**`tabs`**: the engine's service with every table the rules use; **`cvTabs_of`**: it gives what a level of conversion asks for.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConPanqueque.Lift.Nf (LeqOwn)
open scoped ConPanqueque.Lift.Nf
open NM.L2

variable {σ : Type}

/-! ### The words of the tables, as numbers -/

theorem MemoA.nu {q : W} (h : MemoA q) : (2147483648 ≤ q.toNat ∧ q.toNat < 8589934592) ∨ (313532612608 ≤ q.toNat ∧ q.toNat < 314069483520) ∨ (68719479328 ≤ q.toNat ∧ q.toNat < 68719479360) := by
  rcases h with h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr h)
theorem AreaCt.nu {q : W} (h : AreaCt q) : 94489280512 ≤ q.toNat ∧ q.toNat < 105226698752 := h
theorem AreaGnu {q : W} (h : AreaGc q) : (68719476784 ≤ q.toNat ∧ q.toNat < 68719477760) ∨ (68719476736 ≤ q.toNat ∧ q.toNat < 68719476752) ∨ (68719477944 ≤ q.toNat ∧ q.toNat < 68719478032) ∨
  q.toNat = 68719478144 ∨ (68719478160 ≤ q.toNat ∧ q.toNat < 68719479296) ∨ (68719479448 ≤ q.toNat ∧ q.toNat < 68719480832) ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ (68719483072 ≤ q.toNat ∧ q.toNat < 68719483232) ∨
  (68719483240 ≤ q.toNat ∧ q.toNat < 68719483408) ∨ (68719483416 ≤ q.toNat ∧ q.toNat < 68719483904) ∨ (68719483968 ≤ q.toNat ∧ q.toNat < 68719484928) ∨
  (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 126701535232) ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 138512695296) ∨
  (172603998208 ≤ q.toNat ∧ q.toNat < 176901062656) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181732900864) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 265214230528) ∨ (273804165120 ≤ q.toNat ∧ q.toNat < 313532612608) ∨
  (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904) ∨
  (8589934592 ≤ q.toNat ∧ q.toNat < 17179869184) ∨ (34359738368 ≤ q.toNat ∧ q.toNat < 68719476736) ∨ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) ∨ (68720001024 ≤ q.toNat ∧ q.toNat < 68720001600) := h
theorem LeqOwn.nu {q : W} (h : LeqOwn q) : q.toNat = 68719477904 ∨ (68719481152 ≤ q.toNat ∧ q.toNat < 68719481216) ∨ (68719481984 ≤ q.toNat ∧ q.toNat < 68719482048) ∨
    (LB0 ≤ q.toNat ∧ q.toNat < LB1) ∨ (POOL ≤ q.toNat ∧ q.toNat < PEND) ∨ (165356240896 ≤ q.toNat ∧ q.toNat < 167503724544) ∨ (171798691840 ≤ q.toNat ∧ q.toNat < 172335562752) := h.num

/-- Services with the same invariant are the same. -/
theorem RestSvc.ext' {A : W → Prop} {T T' : RestSvc σ A} (h : ∀ g m φ I fs, T.J g m φ I fs ↔ T'.J g m φ I fs) : T = T' := by
  obtain ⟨J, a, b⟩ := T
  obtain ⟨J', a', b'⟩ := T'
  obtain rfl : J = J' := by funext g m φ I fs; exact propext (h g m φ I fs)
  rfl
/-! ### The layers -/

/-- **The tables `T`, and what else the constants satisfy.** -/
def RestSvc.withMore (T : RestSvc σ AtA) (Lp : Nat → Nat) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ CtMore Lp fs.ct
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, by rw [h3.ct]; exact h.2⟩
  pool h := ⟨T.pool h.1, h.2⟩

/-- A class of a constant is written among the words of the constants. -/
theorem ct_out {C : Ctx} (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) {m m' : W → W} {w x : W} (hw : w.toNat < 2 ^ 25) (hs : st8 C m (94489280512 + w <<< (7 : Nat) + 2) x = some m') :
    ∀ q, ¬ AreaCt q → m' q = m q := by
  have a2 := ctA hw (k := 2) (by decide)
  have a8 := Memo.align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
  rw [show (2 : W).toNat = 2 from rfl] at a2
  have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
  obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ ha (by omega))
  obtain rfl := Option.some.inj (hs.symm.trans e)
  exact fun q hq => h2 q fun e => hq (e ▸ ha)

theorem putF_col {g : Gh} {v u : Nat} {w : W} {c : Nat} (h : c < 6) : (g.putF v w).col c u = g.col c u := ite_eq_right fun q => absurd q.1 (by omega)
theorem putF_and {g : Gh} {v : Nat} {w x : W} (h : w &&& 3 = g.col 6 v &&& 3) (e : x = g.col 6 v ∨ x = w) : x &&& 3 = g.col 6 v &&& 3 := e.elim (fun e => by rw [e]) fun e => by rw [e]; exact h

section
variable {C : Ctx} {hD : DomL C} {e : List Ent} {l : List (Nat × Nat)} {c : Lsp} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp}
  {ch : W} {T : RestSvc σ AtA} {Tw : W → RestSvc σ AtA} {Tf : List Ent → RestSvc σ AtA}

/-- A verdict does not touch the classes. -/
theorem clsRep_pf {g : Gh} {m m' : W → W} {fs : State} {l : List (Nat × Bool)} {v : Nat} {w : W} (h : ClsRep C ops io cmp g m fs) (hle : fs.Le (setT (setPf l) fs)) (hv : v < fs.vals.size)
    (hw : w &&& 3 = g.col 6 v &&& 3) (hm : ∀ q, AreaCt q → m' q = m q) : ClsRep C ops io cmp (g.putF v w) m' (setT (setPf l) fs) := by
  have hK := h.keep (g' := g) (fs' := setT (setPf l) fs) ⟨hle, rfl⟩ (fun _ => rfl) hm
  refine { hK with vz := fun u hu => (ite_eq_right (by have hu : fs.vals.size ≤ u := hu; omega)).trans (h.vz u hu), v := fun u u0 u1 => ?_ }
  by_cases e : u = v
  · subst e
    rw [show (g.putF u w).col 6 u = _ from ite_eq_left ⟨Nat.le_refl _, rfl⟩, hw]; exact hK.v u u0 u1
  · rw [show (g.putF v w).col 6 u = _ from ite_eq_right fun q => e q.2]; exact hK.v u u0 u1

/-- A class does not touch the verdicts. -/
theorem pfRep_cls {g : Gh} {fs : State} {v : Nat} {w : W} (h : PfRep g fs) (hv : v < fs.vals.size) (hw : w.toNat < 4) : PfRep (g.putF v (g.col 6 v ||| w)) fs := by
  have h0 : w &&& 48 = 0 := by
    have : ∀ n, n < 4 → (BitVec.ofNat 64 n &&& 48 : W) = 0 := by decide
    have q := this _ hw; rwa [← w_ofNat] at q
  refine ⟨fun u hu => (ite_eq_right (by omega)).trans (h.vz u hu), fun u u0 u1 => ?_, h.rg⟩
  by_cases e : u = v
  · subst e
    rw [show (g.putF u (g.col 6 u ||| w)).col 6 u = _ from ite_eq_left ⟨Nat.le_refl _, rfl⟩, BitVec.and_or_distrib_right, h0]; exact BitVec.or_zero.trans (h.v u u0 u1)
  · rw [show (g.putF v (g.col 6 v ||| w)).col 6 u = _ from ite_eq_right fun q => e q.2]; exact h.v u u0 u1

/-! Cheap inference and the grade -/
theorem TyIn.withPf (h : TyIn C Tw) : TyIn C fun ch => (Tw ch).withPf :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep h2.le (by have q := congrArg Tabs.prf h2.rest; exact q) (fun v => h2.col 6 v (by decide))⟩⟩
theorem TyIn.withPr (h : TyIn C Tw) : TyIn C fun ch => (Tw ch).withPr C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep hD (IdExt.refl _ _) h2.le (fun neg => by cases neg <;> first | (have q := congrArg Tabs.pos h2.rest; exact q) | (have q := congrArg Tabs.neg h2.rest; exact q)) fun q hq => h2.out q (fun c => by have := MemoA.nu c; have := PrOwn.num hq; omega) (fun c => by have := TyOwn.num c; have := PrOwn.num hq; omega)⟩⟩
theorem TyIn.withSub (h : TyIn C Tw) : TyIn C fun ch => (Tw ch).withSub C hD :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.frame hD fun q hq => h2.out q (fun c => by have := MemoA.nu c; have := SubOwn.num hq; omega) (fun c => by have := TyOwn.num c; have := SubOwn.num hq; omega)⟩⟩
theorem TyIn.withMore (h : TyIn C Tw) : TyIn C fun ch => (Tw ch).withMore Lp :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by rw [h2.le.ct]; exact hj.2⟩⟩
theorem TyIn.withSip (h : TyIn C Tw) : TyIn C fun ch => (Tw ch).withSip l :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep (IdExt.refl _ _) h2.le (by have q := congrArg Tabs.sip h2.rest; exact q) fun q hq => h2.out q (fun c => by have := MemoA.nu c; have := SipOwn.num hq; omega) (fun c => by have := TyOwn.num c; have := SipOwn.num hq; omega)⟩⟩

/-! The verdicts -/
theorem pfFree_tyBase : PfFree (tyBase (σ := σ) C hD ch) := fun hj h1 h2 h3 h4 h5 => by exact TyRep.keep hD hj (IdExt.refl _ _) h2 rfl rfl rfl (fun _ => putF_col (by decide)) fun q hq => h3 q (fun c => by have := MemoA.nu c; have := TyOwn.num hq; omega)
theorem PfIn.withPr (h : PfIn T) : PfIn (T.withPr C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.keep hD (IdExt.refl _ _) h2 (fun neg => by cases neg <;> rfl) fun q hq => h3 q (fun c => by have := MemoA.nu c; have := PrOwn.num hq; omega)⟩⟩
theorem PfIn.withFy (h : PfIn T) : PfIn (T.withFy C hD e) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.keep hD (IdExt.refl _ _) h2 rfl rfl (fun _ => putF_col (by decide)) rfl fun q hq => h3 q (fun c => by have := MemoA.nu c; have := FyOwn.num hq; omega)⟩⟩
theorem PfIn.withCh (h : PfIn T) : PfIn (T.withCh C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.keep hD (IdExt.refl _ _) h2 rfl fun q hq => h3 q (fun c => by have := MemoA.nu c; have := ChOwn.num hq; omega)⟩⟩
theorem PfIn.withSub (h : PfIn T) : PfIn (T.withSub C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.frame hD fun q hq => h3 q (fun c => by have := MemoA.nu c; have := SubOwn.num hq; omega)⟩⟩
theorem PfIn.withLeq (h : PfIn T) : PfIn (T.withLeq C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.frame hD (.refl _) fun q hq => h3 q (fun c => by have := MemoA.nu c; have := LeqOwn.nu hq; omega)⟩⟩
theorem PfIn.withCt (h : PfIn T) : PfIn (T.withCt C S Lp Rl nn) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.keep rfl (.refl _) fun q hq => h3 q (fun c => by have := MemoA.nu c; have := AreaCt.nu hq; omega)⟩⟩
theorem PfIn.withCfg {F : W → W} (h : PfIn T) : PfIn (T.withCfg C F) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.keep h1 (.refl _) fun q hq => h3 q (fun c => by have := MemoA.nu c; have := AreaGnu hq; omega)⟩⟩
theorem PfIn.withMore (h : PfIn T) : PfIn (T.withMore Lp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2⟩⟩
theorem PfIn.withCls (h : PfIn T) : PfIn (T.withCls C ops io cmp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact clsRep_pf hj.2 h2 h4 h5 fun q hq => h3 q (fun c => by have := MemoA.nu c; have := AreaCt.nu hq; omega)⟩⟩
theorem PfIn.withSip (h : PfIn T) : PfIn (T.withSip l) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.keep (IdExt.refl _ _) h2 rfl fun q hq => h3 q (fun c => by have := MemoA.nu c; have := SipOwn.num hq; omega)⟩⟩
theorem PfIn.withLsp (h : PfIn T) : PfIn (T.withLsp c) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 h5 h6 => ⟨h.put hj.1 h1 h2 h3 h4 h5 h6, by exact hj.2.frame fun q hq => h3 q (fun c => by have := MemoA.nu c; have := LspOwn.num hq; omega)⟩⟩

/-! The pairs -/
theorem prFree_tyBase : PrFree (tyBase (σ := σ) C hD ch) := fun hj h1 h2 => by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact TyRep.keep hD hj (IdExt.refl _ _) hle rfl (by cases n <;> rfl) (by cases n <;> rfl) (fun _ => rfl) fun q hq => ho q (fun c => by have := PrOwn.num c; have := TyOwn.num hq; omega)
theorem PrFree.withPf (h : PrFree T) : PrFree (T.withPf) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep hle (by cases n <;> rfl) (fun _ => rfl)⟩
theorem PrIn.withFy (h : PrIn C T) : PrIn C (T.withFy C hD e) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep hD (IdExt.refl _ _) hle rfl (by cases n <;> rfl) (fun _ => rfl) rfl fun q hq => ho q (fun c => by have := PrOwn.num c; have := FyOwn.num hq; omega)⟩⟩
theorem PrIn.withCh (h : PrIn C T) : PrIn C (T.withCh C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep hD (IdExt.refl _ _) hle (by cases n <;> rfl) fun q hq => ho q (fun c => by have := PrOwn.num c; have := ChOwn.num hq; omega)⟩⟩
theorem PrIn.withSub (h : PrIn C T) : PrIn C (T.withSub C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.frame hD fun q hq => ho q (fun c => by have := PrOwn.num c; have := SubOwn.num hq; omega)⟩⟩
theorem PrIn.withLeq (h : PrIn C T) : PrIn C (T.withLeq C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.frame hD (.refl _) fun q hq => ho q (fun c => by have := PrOwn.num c; have := LeqOwn.nu hq; omega)⟩⟩
theorem PrIn.withCt (h : PrIn C T) : PrIn C (T.withCt C S Lp Rl nn) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep rfl (.refl _) fun q hq => ho q (fun c => by have := PrOwn.num c; have := AreaCt.nu hq; omega)⟩⟩
theorem PrIn.withCfg {F : W → W} (h : PrIn C T) : PrIn C (T.withCfg C F) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep h1 (.refl _) fun q hq => ho q (fun c => by have := PrOwn.num c; have := AreaGnu hq; omega)⟩⟩
theorem PrIn.withMore (h : PrIn C T) : PrIn C (T.withMore Lp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2⟩⟩
theorem PrIn.withCls (h : PrIn C T) : PrIn C (T.withCls C ops io cmp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep ⟨hle, rfl⟩ (fun _ => rfl) fun q hq => ho q (fun c => by have := PrOwn.num c; have := AreaCt.nu hq; omega)⟩⟩
theorem PrIn.withSip (h : PrIn C T) : PrIn C (T.withSip l) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.keep (IdExt.refl _ _) hle (by cases n <;> rfl) fun q hq => ho q (fun c => by have := PrOwn.num c; have := SipOwn.num hq; omega)⟩⟩
theorem PrIn.withLsp (h : PrIn C T) : PrIn C (T.withLsp c) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨n, l, rfl⟩ := h2.tab; exact hj.2.frame fun q hq => ho q (fun c => by have := PrOwn.num c; have := LspOwn.num hq; omega)⟩⟩

/-! Full inference -/
theorem FyFree.withPf (h : FyFree T) : FyFree (T.withPf) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by have hle := h2.le; have ho := h2.out; have hc := h2.col; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2.keep hle rfl (fun v => hc 6 v (by decide))⟩
theorem FyFree.withPr (h : FyFree T) : FyFree (T.withPr C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by have hle := h2.le; have ho := h2.out; have hc := h2.col; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2.keep hD (IdExt.refl _ _) hle (fun neg => by cases neg <;> rfl) fun q hq => ho q (fun c => by have := AreaS.cases c; have := PrOwn.num hq; omega) (fun c => by have := FyOwn.num c; have := PrOwn.num hq; omega)⟩
theorem FyIn.withMore (h : FyIn C Tf) : FyIn C fun e => (Tf e).withMore Lp :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; have hc := h2.col; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2⟩⟩
theorem FyIn.withSip (h : FyIn C Tf) : FyIn C fun e => (Tf e).withSip l :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; have hc := h2.col; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2.keep (IdExt.refl _ _) hle rfl fun q hq => ho q (fun c => by have := AreaS.cases c; have := SipOwn.num hq; omega) (fun c => by have := FyOwn.num c; have := SipOwn.num hq; omega)⟩⟩

/-! The checks at a λ -/
theorem ChFree.withPf (h : ChFree T) : ChFree (T.withPf) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by have hle := h2.le; have ho := h2.out; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2.keep hle rfl (fun _ => rfl)⟩
theorem ChFree.withPr (h : ChFree T) : ChFree (T.withPr C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by have hle := h2.le; have ho := h2.out; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2.keep hD (IdExt.refl _ _) hle (fun neg => by cases neg <;> rfl) fun q hq => ho q (fun c => by have := ChOwn.num c; have := PrOwn.num hq; omega)⟩
theorem ChIn.withMore (h : ChIn C T) : ChIn C (T.withMore Lp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2⟩⟩
theorem ChIn.withSip (h : ChIn C T) : ChIn C (T.withSip l) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by have hle := h2.le; have ho := h2.out; obtain ⟨l, rfl⟩ := h2.tab; exact hj.2.keep (IdExt.refl _ _) hle rfl fun q hq => ho q (fun c => by have := ChOwn.num c; have := SipOwn.num hq; omega)⟩⟩

/-! The substitution -/
theorem subFree_tyBase : SubFree (tyBase (σ := σ) C hD ch) := fun hj h1 h2 => by exact TyRep.keep hD hj (IdExt.refl _ _) (.refl _) rfl rfl rfl (fun _ => rfl) fun q hq => h2 q (fun c => by have := SubOwn.num c; have := TyOwn.num hq; omega)
theorem SubFree.withPf (h : SubFree T) : SubFree (T.withPf) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep (.refl _) rfl (fun _ => rfl)⟩
theorem SubFree.withPr (h : SubFree T) : SubFree (T.withPr C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) (fun neg => by cases neg <;> rfl) fun q hq => h2 q (fun c => by have := SubOwn.num c; have := PrOwn.num hq; omega)⟩
theorem SubIn.withLeq (h : SubIn C T) : SubIn C (T.withLeq C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.frame hD (.refl _) fun q hq => h3 q (fun c => by have := SubOwn.num c; have := LeqOwn.nu hq; omega)⟩⟩
theorem SubIn.withCt (h : SubIn C T) : SubIn C (T.withCt C S Lp Rl nn) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep rfl (.refl _) fun q hq => h3 q (fun c => by have := SubOwn.num c; have := AreaCt.nu hq; omega)⟩⟩
theorem SubIn.withCfg {F : W → W} (h : SubIn C T) : SubIn C (T.withCfg C F) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep h1 (.refl _) fun q hq => h3 q (fun c => by have := SubOwn.num c; have := AreaGnu hq; omega)⟩⟩
theorem SubIn.withMore (h : SubIn C T) : SubIn C (T.withMore Lp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2⟩⟩
theorem SubIn.withCls (h : SubIn C T) : SubIn C (T.withCls C ops io cmp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep ⟨(.refl _), rfl⟩ (fun _ => rfl) fun q hq => h3 q (fun c => by have := SubOwn.num c; have := AreaCt.nu hq; omega)⟩⟩
theorem SubIn.withSip (h : SubIn C T) : SubIn C (T.withSip l) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep (IdExt.refl _ _) (.refl _) rfl fun q hq => h3 q (fun c => by have := SubOwn.num c; have := SipOwn.num hq; omega)⟩⟩

/-! The comparison of levels -/
theorem LeqFree.withPf (h : LeqFree T) : LeqFree (T.withPf) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep (.refl _) rfl (fun _ => rfl)⟩
theorem LeqFree.withPr (h : LeqFree T) : LeqFree (T.withPr C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) (fun neg => by cases neg <;> rfl) fun q hq => h2 q (fun c => by have := LeqOwn.nu c; have := PrOwn.num hq; omega)⟩
theorem LeqFree.withSub (h : LeqFree T) : LeqFree (T.withSub C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.frame hD fun q hq => h2 q (fun c => by have := LeqOwn.nu c; have := SubOwn.num hq; omega)⟩
theorem LeqIn.withCfg {F : W → W} (h : LeqIn C T) : LeqIn C (T.withCfg C F) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep h1 (.refl _) fun q hq => h3 q (fun c => by have := LeqOwn.nu c; have := AreaGnu hq; omega)⟩⟩
theorem LeqIn.withMore (h : LeqIn C T) : LeqIn C (T.withMore Lp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2⟩⟩
theorem LeqIn.withSip (h : LeqIn C T) : LeqIn C (T.withSip l) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.keep (IdExt.refl _ _) (.refl _) rfl fun q hq => h3 q (fun c => by have := LeqOwn.nu c; have := SipOwn.num hq; omega)⟩⟩
theorem LeqIn.withLsp (h : LeqIn C T) : LeqIn C (T.withLsp c) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by exact hj.2.frame fun q hq => h3 q (fun c => by have := LeqOwn.nu c; have := LspOwn.num hq; omega)⟩⟩

/-! The pairs of a substitution -/
theorem lspFree_tyBase : LspFree (tyBase (σ := σ) C hD ch) := fun hj h1 h2 => by exact TyRep.keep hD hj (IdExt.refl _ _) (.refl _) rfl rfl rfl (fun _ => rfl) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := TyOwn.num hq; omega)
theorem LspFree.withPf (h : LspFree T) : LspFree (T.withPf) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep (.refl _) rfl (fun _ => rfl)⟩
theorem LspFree.withPr (h : LspFree T) : LspFree (T.withPr C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) (fun neg => by cases neg <;> rfl) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := PrOwn.num hq; omega)⟩
theorem LspFree.withSub (h : LspFree T) : LspFree (T.withSub C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.frame hD fun q hq => h2 q (fun c => by have := LspOwn.num c; have := SubOwn.num hq; omega)⟩
theorem LspFree.withLeq (h : LspFree T) : LspFree (T.withLeq C hD) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.frame hD (.refl _) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := LeqOwn.nu hq; omega)⟩
theorem LspFree.withCt (h : LspFree T) : LspFree (T.withCt C S Lp Rl nn) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep rfl (.refl _) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := AreaCt.nu hq; omega)⟩
theorem LspFree.withCfg {F : W → W} (h : LspFree T) : LspFree (T.withCfg C F) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep h1 (.refl _) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := AreaGnu hq; omega)⟩
theorem LspFree.withMore (h : LspFree T) : LspFree (T.withMore Lp) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2⟩
theorem LspFree.withCls (h : LspFree T) : LspFree (T.withCls C ops io cmp) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep ⟨(.refl _), rfl⟩ (fun _ => rfl) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := AreaCt.nu hq; omega)⟩
theorem LspFree.withSip (h : LspFree T) : LspFree (T.withSip l) := fun hj h1 h2 => ⟨h hj.1 h1 h2, by exact hj.2.keep (IdExt.refl _ _) (.refl _) rfl fun q hq => h2 q (fun c => by have := LspOwn.num c; have := SipOwn.num hq; omega)⟩

/-! The pairs in progress -/
theorem sipFree_tyBase : SipFree (tyBase (σ := σ) C hD ch) := fun hj h1 h2 h3 => by exact TyRep.keep hD hj (IdExt.refl _ _) h2 rfl rfl rfl (fun _ => rfl) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := TyOwn.num hq; omega)
theorem SipFree.withPf (h : SipFree T) : SipFree (T.withPf) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep h2 rfl (fun _ => rfl)⟩
theorem SipFree.withPr (h : SipFree T) : SipFree (T.withPr C hD) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep hD (IdExt.refl _ _) h2 (fun neg => by cases neg <;> rfl) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := PrOwn.num hq; omega)⟩
theorem SipFree.withFy (h : SipFree T) : SipFree (T.withFy C hD e) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep hD (IdExt.refl _ _) h2 rfl rfl (fun _ => rfl) rfl fun q hq => h3 q (fun c => by have := SipOwn.num c; have := FyOwn.num hq; omega)⟩
theorem SipFree.withCh (h : SipFree T) : SipFree (T.withCh C hD) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep hD (IdExt.refl _ _) h2 rfl fun q hq => h3 q (fun c => by have := SipOwn.num c; have := ChOwn.num hq; omega)⟩
theorem SipFree.withSub (h : SipFree T) : SipFree (T.withSub C hD) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.frame hD fun q hq => h3 q (fun c => by have := SipOwn.num c; have := SubOwn.num hq; omega)⟩
theorem SipFree.withLeq (h : SipFree T) : SipFree (T.withLeq C hD) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.frame hD (.refl _) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := LeqOwn.nu hq; omega)⟩
theorem SipFree.withCt (h : SipFree T) : SipFree (T.withCt C S Lp Rl nn) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep rfl (.refl _) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := AreaCt.nu hq; omega)⟩
theorem SipFree.withCfg {F : W → W} (h : SipFree T) : SipFree (T.withCfg C F) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep h1 (.refl _) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := AreaGnu hq; omega)⟩
theorem SipFree.withMore (h : SipFree T) : SipFree (T.withMore Lp) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2⟩
theorem SipFree.withCls (h : SipFree T) : SipFree (T.withCls C ops io cmp) := fun hj h1 h2 h3 => ⟨h hj.1 h1 h2 h3, by exact hj.2.keep ⟨h2, rfl⟩ (fun _ => rfl) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := AreaCt.nu hq; omega)⟩

/-! The classes -/
theorem ClsFree.withPf (h : ClsFree C T) : ClsFree C T.withPf where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, pfRep_cls hj.2 hv hw⟩
  c hj hw hs := ⟨h.c hj.1 hw hs, hj.2⟩
theorem ClsFree.withPr (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withPr C hD) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) (fun neg => by cases neg <;> rfl) fun q hq => hm q (fun c => by have := MemoA.nu c; have := PrOwn.num hq; omega)⟩
  c hj hw hs := ⟨h.c hj.1 hw hs, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) (fun neg => by cases neg <;> rfl) fun q hq => ct_out hd hw hs q (fun c => by have := AreaCt.nu c; have := PrOwn.num hq; omega)⟩
theorem ClsFree.withSub (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withSub C hD) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, by exact hj.2.frame hD fun q hq => hm q (fun c => by have := MemoA.nu c; have := SubOwn.num hq; omega)⟩
  c hj hw hs := ⟨h.c hj.1 hw hs, by exact hj.2.frame hD fun q hq => ct_out hd hw hs q (fun c => by have := AreaCt.nu c; have := SubOwn.num hq; omega)⟩
theorem ClsFree.withMore (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withMore Lp) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, by exact hj.2⟩
  c hj hw hs := ⟨h.c hj.1 hw hs, by exact hj.2⟩
theorem ClsFree.withSip (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withSip l) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, by exact hj.2.keep (IdExt.refl _ _) (.refl _) rfl fun q hq => hm q (fun c => by have := MemoA.nu c; have := SipOwn.num hq; omega)⟩
  c hj hw hs := ⟨h.c hj.1 hw hs, by exact hj.2.keep (IdExt.refl _ _) (.refl _) rfl fun q hq => ct_out hd hw hs q (fun c => by have := AreaCt.nu c; have := SipOwn.num hq; omega)⟩
theorem ClsFree.withLsp (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withLsp c) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, by exact hj.2.frame fun q hq => hm q (fun c => by have := MemoA.nu c; have := LspOwn.num hq; omega)⟩
  c hj hw hs := ⟨h.c hj.1 hw hs, by exact hj.2.frame fun q hq => ct_out hd hw hs q (fun c => by have := AreaCt.nu c; have := LspOwn.num hq; omega)⟩
end

/-! ### All of them -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp}

/-- The tables below the classes. -/
def tb0 (C : Ctx) (hD : DomL C) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (ch : W) (e : List Ent) : RestSvc σ AtA :=
  ((((((((((tyBase C hD ch).withMach C).withPf).withPr C hD).withFy C hD e).withCh C hD).withSub C hD).withLeq C hD).withCt C S Lp Rl nn).withCfg C S.fe).withMore Lp

theorem MIn.withMore' {T : RestSvc σ AtA} (h : MIn C T) : MIn C (T.withMore Lp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, hj.2⟩⟩

/-- **The tables of the engine** at the grade `ch`, with the entries `e` pending. -/
noncomputable def tb (C : Ctx) (hD : DomL C) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (slot : Nat → Nat → Nat) (cmp : LvlCmp) (ch : W) (e : List Ent) : RestSvc σ AtA :=
  (tb0 C hD S Lp Rl nn ch e).withCls C (lvlOps slot) (lvlInst slot) cmp

/-- The classes may be put last. -/
theorem tb_comm (ch : W) (e : List Ent) (l : List (Nat × Nat)) (c : Lsp) : (((tb (σ := σ) C hD S Lp Rl nn slot cmp ch e).withSip l).withLsp c) =
    ((((tb0 C hD S Lp Rl nn ch e).withSip l).withLsp c).withCls C (lvlOps slot) (lvlInst slot) cmp) :=
  RestSvc.ext' fun _ _ _ _ _ => ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩, h.1.2⟩⟩

theorem sipFree_tb (ch : W) (e : List Ent) : SipFree (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e) :=
  (SipFree.withCls (SipFree.withMore (SipFree.withCfg (SipFree.withCt (SipFree.withLeq (SipFree.withSub (SipFree.withCh (SipFree.withFy (SipFree.withPr (SipFree.withPf (SipFree.withMach sipFree_tyBase)))))))))))

theorem lspFree_tb (ch : W) (e : List Ent) : LspFree (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e) :=
  (LspFree.withCls (LspFree.withMore (LspFree.withCfg (LspFree.withCt (LspFree.withLeq (LspFree.withSub (LspFree.withCh (LspFree.withFy (LspFree.withPr (LspFree.withPf (LspFree.withMach lspFree_tyBase)))))))))))

/-- **The tables of the engine are what conversion asks for**; the index is the stack of pairs under comparison. -/
theorem cvTabs_of (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hDb : Big.DomB C) (hBl : Blob.DomBl C) (hDs : Big.DomS C)
    (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) :
    CvTabs hctx hD hX slot S Lp Rl cmp (fun (l : List (Nat × Nat)) e => (tb C hD S Lp Rl nn slot cmp 0 e).withSip l) (fun l ch => (tb C hD S Lp Rl nn slot cmp ch []).withSip l) nn where
  cmpOK := hcmp
  err1 := hX1
  env := hV
  domB := hDb
  domBl := hBl
  domS := hDs
  grade _ := rfl
  ty _ := (tyIn_tyBase hD).withMach.withPf.withPr.withFy.withCh.withSub.withLeq hD |>.withCt.withCfg.withMore.withCls.withSip
  leq _ _ _ := (leqIn_withLeq (LeqFree.withSub (LeqFree.withCh (LeqFree.withFy (LeqFree.withPr (LeqFree.withPf (LeqFree.withMach (leqFree_tyBase hD _)))))))).withCt.withCfg.withMore.withCls.withSip.withLsp
  ct _ _ _ := fun _ _ _ _ _ h => h.1.1.1.1.1.2
  more _ _ _ := fun h => h.1.1.1.2
  cfg _ _ _ := fun h => h.1.1.1.1.2.toCfgTab
  ar _ _ _ := fun _ _ _ _ _ h => h.1.1.2.ar
  cls _ _ _ := by
    rw [tb_comm]
    exact clsIn_of hV ((((((((((((clsFree_tyBase hD hd _).withMach hd).withPf.withPr hd).withFy hd).withCh hd).withSub hd).withLeq hD hd).withCt hd) |> (clsFree_withCfg · hd)).withMore hd).withSip hd).withLsp hd)
  pf _ _ _ := (pfIn_withPf (PfFree.withMach pfFree_tyBase)).withPr.withFy.withCh.withSub.withLeq.withCt.withCfg.withMore.withCls.withSip.withLsp
  pr _ _ := (prIn_withPr (PrFree.withPf (PrFree.withMach prFree_tyBase))).withFy.withCh.withSub.withLeq.withCt.withCfg.withMore.withCls.withSip.withLsp
  fy _ := ((((fyIn_withFy (FyFree.withPr (FyFree.withPf (FyFree.withMach (fyFree_tyBase hD 0))))).withCh.withSub hD).withLeq hD).withCt.withCfg.withMore.withCls).withSip
  lsp _ _ := LspFree.withSip (lspFree_tb 0 _)
  sub _ := (subIn_withSub (SubFree.withCh (SubFree.withFy (SubFree.withPr (SubFree.withPf (SubFree.withMach subFree_tyBase)))))).withLeq.withCt.withCfg.withMore.withCls.withSip
  ch _ := (((((chIn_withCh (ChFree.withFy (ChFree.withPr (ChFree.withPf (ChFree.withMach (chFree_tyBase hD 0)))))).withSub hD).withLeq hD).withCt).withCfg.withMore.withCls).withSip

theorem tb_cheap {e : List Ent} {g m φ I fs} (h : (tb (σ := σ) C hD S Lp Rl nn slot cmp 0 e).J g m φ I fs) : ld64 C m 68719477808 = some 0 := h.1.1.1.1.1.1.1.1.1.1.1.chp

/-- The engine's tables hold the machine's memory. -/
theorem mIn_tb (ch : W) (e : List Ent) : MIn C (tb (σ := σ) C hD S Lp Rl nn slot cmp ch e) :=
  ⟨fun h => h.1.1.1.1.1.1.1.1.1.1.2.now, fun h h1 h2 h3 h4 => (MIn.withCls (MIn.withMore' (MIn.withCfg (MIn.withCt (MIn.withLeq (MIn.withSub (MIn.withCh (MIn.withFy (MIn.withPr (MIn.withPf (mIn_withMach mFree_tyBase))))))))))).put h h1 h2 h3 h4⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cvTabs_of
#print axioms ConPanqueque.Lift.Stores.sipFree_tb
