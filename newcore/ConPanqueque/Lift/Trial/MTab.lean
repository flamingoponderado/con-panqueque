import ConPanqueque.Lift.Trial.CvTie
import ConPanqueque.Lift.Trial.MInv

/-!
# Trial: the memory of the head machine among the tables of the engine

**`RestSvc.withMach`**: the tables `T`, and the machine's invariant with the objects that the ghost `Gh.pool` pins.  The service keeps the invariant as it was in some earlier state
(`MSnap`): that needs nothing of the state now, and **`MSnap.now`** gives it for the state now.  **`MIn`**: a service that holds the machine's memory and lets the machine write it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConPanqueque.Lift.Nf (LeqOwn)
open scoped ConPanqueque.Lift.Nf
open NM.L2

variable {σ : Type}

/-! ### The words -/

/-- What the machine writes: its area, and the cells `GLOB + 0xA00 .. 0xA80` without the budget cells. -/
def MaOwn (q : W) : Prop := (265214230528 ≤ q.toNat ∧ q.toNat < 273804165120) ∨ (68719479296 ≤ q.toNat ∧ q.toNat < 68719479328) ∨ (68719479360 ≤ q.toNat ∧ q.toNat < 68719479424)

theorem AreaMa.num {q : W} (h : AreaMa q) : (265214230528 ≤ q.toNat ∧ q.toNat < 273804165120) ∨ (68719479296 ≤ q.toNat ∧ q.toNat < 68719479328) ∨ (68719479360 ≤ q.toNat ∧ q.toNat < 68719479424) := by
  unfold AreaMa at h; omega
theorem AreaMa.own {q : W} (h : AreaMa q) : MaOwn q := h.num

theorem MaOwn.out {q : W} (h : MaOwn q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ ¬ FuelA q := by
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e5 : GSS.toNat = 68719477760 := rfl
  have e6 : SSBn = 143881404416 := rfl
  have e7 : VN.toNat = 68719477768 := rfl
  have e8 : SPP.toNat = 68719477776 := rfl
  have e9 : FWP.toNat = 68719477784 := rfl
  unfold MaOwn at h
  refine ⟨?_, ?_, fun q => by omega⟩
  · rintro ((c | c | c) | c | c | c | c | rfl | c)
    · rcases c with c | rfl | rfl | c | c | c <;> omega
    · rcases c with c | rfl | c | c <;> omega
    · unfold AreaM at c; omega
    · unfold AreaC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT at c; omega
    · omega
    · have := c.imp LvA.num Lit.LtA.num; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; omega

/-! ### The snapshot -/

theorem IdExt.trans_later {I0 I I' : IdMap} {s0 s : State} (h : IdExt I0 I s0) (hl : Later s0 s) (h' : IdExt I I' s) : IdExt I0 I' s0 where
  V v hv := (h'.V v (hl.le.vlt hv)).trans (h.V v hv)
  F f hf := by
    have q := hl.frames f _ (Array.getElem?_eq_getElem hf)
    exact (h'.F f (Array.getElem?_eq_some_iff.mp q).1).trans (h.F f hf)
  N := h'.N.trans h.N
  T n f hn := by rw [h'.T n f (by rw [h.T n f hn]; exact hn), h.T n f hn]

/-- The machine's invariant as it was in an earlier state. -/
def MSnap (C : Ctx) (p : MStore) (m : W → W) (I : IdMap) (s : State) : Prop := ∃ I0 s0, s0.WF ∧ IdExt I0 I s0 ∧ Later s0 s ∧ MInv C p m I0 s0

section
variable {C : Ctx} {p : MStore} {m m' : W → W} {I I' : IdMap} {s t : State}

theorem MSnap.of (h : MInv C p m I s) (hw : s.WF) : MSnap C p m I s := ⟨I, s, hw, .refl _ _, .refl _, h⟩
/-- **The invariant in the state now.** -/
theorem MSnap.now (h : MSnap C p m I s) : MInv C p m I s := by
  obtain ⟨I0, s0, h1, h2, h3, h4⟩ := h; exact h4.keep h2 h3 h1 fun _ _ => rfl
theorem MSnap.keep (h : MSnap C p m I s) (hx : IdExt I I' s) (hl : Later s t) (hm : ∀ q, AreaMa q → m' q = m q) : MSnap C p m' I' t := by
  obtain ⟨I0, s0, h1, h2, h3, h4⟩ := h
  exact ⟨I0, s0, h1, h2.trans_later h3 hx, h3.trans hl, h4.keep (.refl _ _) (.refl _) h1 hm⟩
end

/-- `g` with other objects pinned. -/
def Gh.mpin (g : Gh) (ms : MStore) : Gh := { g with pool := ⟨g.pool.w, ms⟩ }

/-- **The tables `T`, and the machine's memory.** -/
def RestSvc.withMach (T : RestSvc σ AtA) (C : Ctx) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ MSnap C g.pool.ms m I fs
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, by
    rw [h6.pool]; exact h.2.keep h2 (.of_le h3) fun q hq => have ⟨a, b, c⟩ := hq.own.out; h7 q a b c⟩
  pool h := ⟨T.pool h.1, h.2⟩

/-- The service holds the machine's memory, and lets it change. -/
structure MIn (C : Ctx) (T : RestSvc σ AtA) : Prop where
  get : ∀ {g m φ I fs}, T.J g m φ I fs → MInv C g.pool.ms m I fs
  put : ∀ {g m m' φ φ' I fs ms}, T.J g m φ I fs → SameF φ φ' → fs.WF → (∀ q, ¬ MaOwn q → m' q = m q) → MInv C ms m' I fs → T.J (g.mpin ms) m' φ' I fs

/-- Tables that do not depend on the machine's memory. -/
def MFree (T : RestSvc σ AtA) : Prop :=
  ∀ {g m m' φ φ' I fs ms}, T.J g m φ I fs → SameF φ φ' → (∀ q, ¬ MaOwn q → m' q = m q) → T.J (g.mpin ms) m' φ' I fs

section
variable {C : Ctx} {hD : DomL C} {e : List Ent} {l : List (Nat × Nat)} {c : Lsp} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ops : AtomOps} {io : InstOps} {cmp : LvlCmp}
  {ch : W} {T : RestSvc σ AtA} {Tw : W → RestSvc σ AtA} {Tf : List Ent → RestSvc σ AtA}

theorem mIn_withMach (h : MFree T) : MIn C (T.withMach C) := ⟨fun hj => hj.2.now, fun hj h1 h2 h3 h4 => ⟨h hj.1 h1 h3, .of h4 h2⟩⟩
theorem mFree_tyBase : MFree (tyBase (σ := σ) C hD ch) := fun hj h1 h2 => by
  exact TyRep.keep hD hj (IdExt.refl _ _) (.refl _) rfl rfl rfl (fun _ => rfl) fun q hq => h2 q (fun c => by unfold MaOwn at c; have := TyOwn.num hq; omega)

/-! The machine's memory below the other tables -/
theorem MIn.withPf (h : MIn C T) : MIn C T.withPf :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep (.refl _) rfl (fun _ => rfl)⟩⟩
theorem MIn.withPr (h : MIn C T) : MIn C (T.withPr C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) (fun neg => by cases neg <;> rfl) fun q hq => h3 q (fun c => by unfold MaOwn at c; have := PrOwn.num hq; omega)⟩⟩
theorem MIn.withFy (h : MIn C T) : MIn C (T.withFy C hD e) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl rfl (fun _ => rfl) rfl fun q hq => h3 q (fun c => by unfold MaOwn at c; have := FyOwn.num hq; omega)⟩⟩
theorem MIn.withCh (h : MIn C T) : MIn C (T.withCh C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep hD (IdExt.refl _ _) (.refl _) rfl fun q hq => h3 q (fun c => by unfold MaOwn at c; have := ChOwn.num hq; omega)⟩⟩
theorem MIn.withSub (h : MIn C T) : MIn C (T.withSub C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.frame hD fun q hq => h3 q (fun c => by unfold MaOwn at c; have := SubOwn.num hq; omega)⟩⟩
theorem MIn.withLeq (h : MIn C T) : MIn C (T.withLeq C hD) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.frame hD (.refl _) fun q hq => h3 q (fun c => by unfold MaOwn at c; have := LeqOwn.num hq; omega)⟩⟩
theorem MIn.withCt (h : MIn C T) : MIn C (T.withCt C S Lp Rl nn) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep rfl (.refl _) fun q hq => h3 q (fun c => by unfold MaOwn at c; unfold AreaCt at hq; omega)⟩⟩
theorem MIn.withCfg {F : W → W} (h : MIn C T) : MIn C (T.withCfg C F) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep h1 (.refl _) fun q hq => h3 q (fun c => by unfold MaOwn at c; unfold AreaG at hq; omega)⟩⟩
theorem MIn.withCls (h : MIn C T) : MIn C (T.withCls C ops io cmp) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep ⟨(.refl _), rfl⟩ (fun _ => rfl) fun q hq => h3 q (fun c => by unfold MaOwn at c; unfold AreaCt at hq; omega)⟩⟩
theorem MIn.withSip (h : MIn C T) : MIn C (T.withSip l) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.keep (IdExt.refl _ _) (.refl _) rfl fun q hq => h3 q (fun c => by unfold MaOwn at c; have := SipOwn.num hq; omega)⟩⟩
theorem MIn.withLsp (h : MIn C T) : MIn C (T.withLsp c) :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 h4 => ⟨h.put hj.1 h1 h2 h3 h4, by exact hj.2.frame fun q hq => h3 q (fun c => by unfold MaOwn at c; have := LspOwn.num hq; omega)⟩⟩

/-! The other tables above the machine's memory -/
theorem MemoA.ma {q : W} (h : MemoA q) (h' : AreaMa q) : False := by
  have h' := h'.num
  rcases h with h | h | h
  · omega
  · omega
  · omega

theorem TyIn.withMach (h : TyIn C Tw) : TyIn C fun ch => (Tw ch).withMach C :=
  ⟨fun hj => h.get hj.1, fun hj h1 h2 h3 => ⟨h.put hj.1 h1 h2 h3, by
    rw [h2.pool]; exact hj.2.keep (IdExt.refl _ _) (.of_le h2.le) fun q hq => h2.out q (fun c => c.ma hq) (fun c => by have := TyOwn.num c; have := hq.num; omega)⟩⟩
theorem PfFree.withMach (h : PfFree T) : PfFree (T.withMach C) := fun hj h1 h2 h3 h4 h5 =>
  ⟨h hj.1 h1 h2 h3 h4 h5, by exact hj.2.keep (IdExt.refl _ _) (.of_le h2) fun q hq => h3 q (fun c => c.ma hq)⟩
theorem PrFree.withMach (h : PrFree T) : PrFree (T.withMach C) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, by exact hj.2.keep (IdExt.refl _ _) (.of_le h2.le) fun q hq => h2.out q (fun c => by have := PrOwn.num c; have := hq.num; omega)⟩
theorem FyFree.withMach (h : FyFree T) : FyFree (T.withMach C) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, by rw [h2.pool]; exact hj.2.keep (IdExt.refl _ _) (.of_le h2.le) fun q hq => h2.out q (fun c => by have := AreaS.cases c; have := hq.num; omega) (fun c => by have := FyOwn.num c; have := hq.num; omega)⟩
theorem ChFree.withMach (h : ChFree T) : ChFree (T.withMach C) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, by exact hj.2.keep (IdExt.refl _ _) (.of_le h2.le) fun q hq => h2.out q (fun c => by have := ChOwn.num c; have := hq.num; omega)⟩
theorem SubFree.withMach (h : SubFree T) : SubFree (T.withMach C) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, by exact hj.2.keep (IdExt.refl _ _) (.refl _) fun q hq => h2 q (fun c => by have := SubOwn.num c; have := hq.num; omega)⟩
theorem LeqFree.withMach (h : LeqFree T) : LeqFree (T.withMach C) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, by exact hj.2.keep (IdExt.refl _ _) (.refl _) fun q hq => h2 q (fun c => by have := LeqOwn.num c; have := hq.num; omega)⟩
theorem LspFree.withMach (h : LspFree T) : LspFree (T.withMach C) := fun hj h1 h2 =>
  ⟨h hj.1 h1 h2, by exact hj.2.keep (IdExt.refl _ _) (.refl _) fun q hq => h2 q (fun c => by have := LspOwn.num c; have := hq.num; omega)⟩
theorem SipFree.withMach (h : SipFree T) : SipFree (T.withMach C) := fun hj h1 h2 h3 =>
  ⟨h hj.1 h1 h2 h3, by exact hj.2.keep (IdExt.refl _ _) (.of_le h2) fun q hq => h3 q (fun c => by have := SipOwn.num c; have := hq.num; omega)⟩
theorem ClsFree.withMach (h : ClsFree C T) (hd : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true) : ClsFree C (T.withMach C) where
  v hj hv hw hm := ⟨h.v hj.1 hv hw hm, by exact hj.2.keep (IdExt.refl _ _) (.refl _) fun q hq => hm q (fun c => c.ma hq)⟩
  c {g m m' φ I fs w x} hj hw hs := ⟨h.c hj.1 hw hs, by
    have a2 := ctA hw (k := 2) (by decide)
    have a8 := Memo.align8_toNat (94489280512 + w <<< (7 : Nat) + 2)
    rw [show (2 : W).toNat = 2 from rfl] at a2
    have ha : AreaCt (align8 (94489280512 + w <<< (7 : Nat) + 2)) := by unfold AreaCt; omega
    obtain ⟨m2, e, -, h2, -⟩ := st8_frame (C := C) (m := m) (a := 94489280512 + w <<< (7 : Nat) + 2) x (hd _ ha (by omega))
    obtain rfl := Option.some.inj (hs.symm.trans e)
    exact hj.2.keep (IdExt.refl _ _) (.refl _) fun q hq => h2 q fun e => by rw [← e] at ha; unfold AreaCt at ha; have := hq.num; omega⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.mIn_withMach
