import ConPanqueque.Lift.Checker.XoInit
import ConPanqueque.Lift.Checker.NmInit
import ConPanqueque.Lift.Checker.LvlStart
import ConPanqueque.Lift.Checker.EngTop
import ConPanqueque.Lift.Checker.EngStart
import ConPanqueque.Lift.Checker.RegAtoms
import ConPanqueque.Lift.Checker.ShPerm

/-!
# the memory before the first text is read

**`boot_wp`**: from a memory with nothing in it but the texts and their lengths, the six functions that `run` calls first.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The memory before the first table is made**: zeros, but for the texts, their lengths, the switch of the re-spelling and its work area. -/
def Blank (m : W → W) : Prop := ∀ q : W, q.toNat % 8 = 0 → 2 ^ 30 ≤ q.toNat → q.toNat < 335007449088 → ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → q.toNat ≠ 68719476736 → q.toNat ≠ 68719478784 → q.toNat ≠ 68719477960 → ¬ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912) → m q = 0

/-- What the last three of the functions before `sc_init` write. -/
def LatW0 (q : W) : Prop := q.toNat = 68719476832 ∨ (68719477760 ≤ q.toNat ∧ q.toNat < 68719477944) ∨ q.toNat = 68719478032 ∨ q.toNat = 68719478040 ∨ q.toNat = 68719478152 ∨ q.toNat = 68719478272 ∨ q.toNat = 68719478280 ∨
  (68719481024 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (68719481216 ≤ q.toNat ∧ q.toNat < 68719481984) ∨ (68719482048 ≤ q.toNat ∧ q.toNat < 68719482112) ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482752) ∨
  (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨ (68719483904 ≤ q.toNat ∧ q.toNat < 68719483968) ∨ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 33) ∨ (312995741696 + 2 ^ 29 ≤ q.toNat ∧ q.toNat < 312995741696 + 2 ^ 30) ∨
  (148176371712 ≤ q.toNat ∧ q.toNat < 148178599936) ∨ (167503724544 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ (181732900864 ≤ q.toNat ∧ q.toNat < 188175351808) ∨ (196765286400 ≤ q.toNat ∧ q.toNat < 224145702912) ∨
  (172335562752 ≤ q.toNat ∧ q.toNat < 172603998208) ∨ (317827579904 ≤ q.toNat ∧ q.toNat < 335007449088) ∨ (138512695296 ≤ q.toNat ∧ q.toNat < 138781130752) ∨ q.toNat = 68719479296 ∨ (68719479328 ≤ q.toNat ∧ q.toNat < 68719479360)

/-- What `sc_init` writes: the cells and the tables of the core on shared terms. -/
def ScW (q : W) : Prop := (68720001024 ≤ q.toNat ∧ q.toNat < 68720001600) ∨ (227903799296 ≤ q.toNat ∧ q.toNat < 237567475712) ∨ (240518168576 ≤ q.toNat ∧ q.toNat < 240518692864) ∨
  (243739394048 ≤ q.toNat ∧ q.toNat < 244276264960) ∨ (244813135872 ≤ q.toNat ∧ q.toNat < 245350006784)

/-- What the last four of the functions write. -/
def LatW (q : W) : Prop := LatW0 q ∨ ScW q

theorem initOwn_lat {q : W} (h : InitOwn q) : LatW0 q := by
  unfold LatW0
  rcases h with h | h | h | h | h | h | h
  · rw [h]; exact .inl rfl
  · omega
  · omega
  · omega
  · omega
  · have := regOwn_num h; omega
  · have := Big.bigOwn_range h; omega

/-- What `fe_init` writes, as ranges. -/
theorem FeW.num {q : W} (h : FeW q) : q.toNat = 68719476744 ∨ q.toNat = 68719476784 ∨ q.toNat = 68719476816 ∨ q.toNat = 68719476824 ∨ q.toNat = 68719476832 ∨ (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478032) ∨
    q.toNat = 68719478144 ∨ q.toNat = 68719478824 ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (68719482880 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483152 ∨ q.toNat = 68719483208 ∨ q.toNat = 68719483232 ∨
    q.toNat = 68719483408 ∨ q.toNat = 68719483416 ∨ q.toNat = 68719483480 ∨ q.toNat = 68719483488 ∨ q.toNat = 68719483616 ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464) ∨
    (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) ∨ (136367308800 ≤ q.toNat ∧ q.toNat < 136367312928) ∨ (172603998208 ≤ q.toNat ∧ q.toNat < 176898965504) ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647711040) ∨ (300647776256 ≤ q.toNat ∧ q.toNat < 300647776600) ∨ q.toNat = 114890375168 := by
  rcases h with h | h | ⟨x, hx, rfl⟩ | h
  · have := h.num; omega
  · unfold WtW at h; omega
  · have go : ∀ x ∈ feCs, x.1.toNat = 68719476744 ∨ x.1.toNat = 68719476784 ∨ x.1.toNat = 68719483144 ∨ x.1.toNat = 68719483152 ∨ x.1.toNat = 68719483208 ∨ x.1.toNat = 68719483232 ∨ x.1.toNat = 68719483408 ∨ x.1.toNat = 68719483416 ∨ x.1.toNat = 68719483616 ∨ x.1.toNat = 114890375168 := by decide
    have := go x hx; omega
  · omega

/-- What `lvl_init` and `bg_init` write besides. -/
def LbW (q : W) : Prop := (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481216) ∨ (68719481984 ≤ q.toNat ∧ q.toNat < 68719482048) ∨ q.toNat = 86973087752

/-- **The front end's start, after all seven.** -/
structure FeJ (C : Ctx) (m0 m : W → W) : Prop where
  tab : ∃ A e, NmT C m 86 Kw A e
  w0 : m 68719483488 = 0
  cell : ∀ i r, WL[i]? = some r → m r.cell = nw (i + 1)
  wat : ∀ i, 1 ≤ i → i < 86 → m (nmr i + 8) >>> (48 : Nat) = nw i
  nd : m 68719476744 = 2147483649
  nnm : m 68719483144 = 1
  nlv : m 68719483152 = 1
  nps : m 68719483208 = 1
  nbl : m 68719483232 = 1
  psi : m 68719483408 = 127775277056
  inb : m 68719483616 = 69793218560
  nmx : m 114890375168 = 1
  c1 : m 68719476816 = 1
  c2 : m 68719476824 = 1
  l1 : (m0 68719476736).toNat < 17112756224
  l2 : (m0 68719478784).toNat < 50327552
  fin : m 68719483480 = 69793218560 + m0 68719476736
  hn : ∃ hn, 2 ^ 20 ≤ hn ∧ hn ≤ 2 ^ 28 ∧ m 68719478024 = nw hn ∧ m 68719478144 = nw (2 ^ 31 + Nd.limF hn)
  tabs : ∀ t ∈ [nXFT, nRWT, nBLOB, nPSET], Fresh' C m t
  cls : ClsT C m

theorem FeI.later (hA : DomAll C) {m0 m' : W → W} {φ : HolFfiState σ} {s : St σ} (h : FeI C m0 φ s) (z1 : m0 68719476816 = 0) (z2 : m0 68719476824 = 0) (o : ∀ q, ¬ LatW q → m' q = s.mem q) : FeJ C m0 m' := by
  obtain ⟨A, e, t⟩ := h.tab
  obtain ⟨hn, n1, n2, n3, n4⟩ := h.hn
  refine ⟨⟨A, e, t.frame hA fun q hq => o q fun c => ?_⟩, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.w0, fun i r hr => (o _ fun c => ?_).trans (h.cell i r hr), fun i i1 i2 => ?_, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.nd, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.nnm,
    (o _ (by unfold LatW LatW0 ScW; decide)).trans h.nlv, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.nps, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.nbl, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.psi, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.inb, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.nmx, (o _ (by unfold LatW LatW0 ScW; decide)).trans (h.c1 z1),
    (o _ (by unfold LatW LatW0 ScW; decide)).trans (h.c2 z2), h.l1, h.l2, (o _ (by unfold LatW LatW0 ScW; decide)).trans h.fin, ⟨hn, n1, n2, (o _ (by unfold LatW LatW0 ScW; decide)).trans n3, (o _ (by unfold LatW LatW0 ScW; decide)).trans n4⟩, fun t ht => ?_, fun b hb => ?_⟩
  · have := WnW.num (.inl hq); unfold LatW LatW0 ScW at c
    unfold NmOwn at hq
    rcases hq with hq | hq | hq | hq
    · omega
    · omega
    · have := ownN hq; omega
    · omega
  · have := (wl_cell r (List.mem_of_getElem? hr)).1; unfold CellW at this; unfold LatW LatW0 ScW at c; omega
  · have := nmr_nat (i := i) (by omega)
    rw [o _ (by unfold LatW LatW0 ScW; omega)]; exact h.wat i i1 i2
  · obtain ⟨ht', d1, p1⟩ := feTabs_rest t ht
    obtain ⟨g, -, -, p2⟩ := feTabs_desc t ht'
    exact (h.tabs t ht).frame (DomAll.reg hA) g fun a ha => o a (by unfold LatW LatW0 ScW; omega)
  · have e := clA_nat hb
    have e' := align8_toNat (136366260224 + nw b)
    exact (ld8_congr (o _ (by unfold LatW LatW0 ScW; omega))).trans (h.cls b hb)

/-- **The memory before the first text is read.** -/
structure Boot (C : Ctx) (m0 : W → W) (φ : HolFfiState σ) (s : St σ) : Prop where
  fe : FeJ C m0 s.mem
  reps : ∀ (name : Nat → Name) (_ : ∀ i j, name i = name j → i = j) (lit : Nat → Nat → Literal), Reps C s.mem (atoms0 name lit)
  big : Big.Kept C (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 (fun _ => none) s.mem
  gss : s.mem GSS = 143881404416
  post : ∃ m1, Region.Post C m1 s.mem ∧ KvOld m1 ∧ ∀ c, c < 2 ^ 27 → s.mem (KVE c) = m1 (KVE c)
  tyt : T64.Map64 C s.mem 68719481408 188175351808 28 fun _ => 0
  tyb : s.mem 68719481408 = 188175351808
  cheap : s.mem 68719477808 = 0
  lvnf : s.mem 68719477904 = 149786984456
  lvt : ∀ t ∈ [nLVEQ, nLVNF], Fresh' C s.mem t
  tabs : ∀ t ∈ xoNT ++ pnNT, Fresh' C s.mem t
  xsp : s.mem 68719478272 = 283467841536
  xd : s.mem 68719478280 = 0
  same : ∀ q, ¬ LbW q → ¬ FeW q → ¬ LatW q → s.mem q = m0 q
  ffi : SameF φ s.ffi
  /-- the core on shared terms knows nothing yet -/
  core : ∀ A, Sh.CoreI C ConLeche.Env.empty s.mem A (2 ^ 31 + 1)

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FeI.later
