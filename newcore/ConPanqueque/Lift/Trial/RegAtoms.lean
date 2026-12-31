import ConPanqueque.Lift.Trial.RegPre

/-!
# Trial: the atoms after the reset of a region

The levels, the lists, the instances and the blobs stay; of the numbers those from some `N` on are gone, and `N` is not below the count of the numbers that nodes refer to
(`SPar.keep`). **`region_reset_atoms`**.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK relName ld32_congr pair)
open ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open NM.L2 (State)

variable {σ : Type}

/-- The atoms without the numbers from `N` on. -/
def cutN (a : NM.L2.Atoms) (N : Nat) : NM.L2.Atoms := { a with litR := fun k x => a.litR k x ∧ (k = 3 → x < N) }

theorem cutN_mix (a : NM.L2.Atoms) (N : Nat) : cutN a N = mix a (cutN a N) := rfl

/-! ### The levels do not see the literals -/

section
variable {C : Ctx} {m m' : W → W} {a b : NM.L2.Atoms}

theorem LvRep.mix (h : LvRep C m a) : LvRep C m (mix a b) := by
  obtain ⟨r, f, r0, h1, h2, h3, h4, h5⟩ := h.ex
  exact ⟨h.cnt, h.pos, h.cap, h.zero, h.name, r, f, r0, fun j hj => have q := h1 j hj; ⟨q.w0, q.w4, q.w8, q.f4, q.fp, q.fz⟩, h2, h3, h4, h5⟩

theorem LsRep.mix (h : LsRep C m a) : LsRep C m (mix a b) := by
  obtain ⟨r, P, h1, h2, q, i⟩ := h
  exact ⟨r, P, h1, h2, ⟨q.cnt, q.fil, q.pos, q.cap, q.r0, fun j hj => have q := q.rows j hj; ⟨q.w0, q.w4, q.w8, q.el⟩, q.den, q.room, q.ne, q.dis, q.inj, q.tab⟩,
    ⟨i.cnt, i.pos, i.cap, i.id, i.rows⟩⟩

theorem Reps.mix (h : Reps C m a) : Reps C m (mix a b) := ⟨LvRep.mix h.lv, LsRep.mix h.ls, h.ml, h.mls, h.mi⟩

theorem NmL.mix {p : Nat} {ps : List ConLeche.Name} (h : NmL C m a p ps) : NmL C m (mix a b) p ps := by
  obtain ⟨h1, h2 | ⟨p0, k, q, h2⟩⟩ := h
  · exact ⟨h1, .inl h2⟩
  · exact ⟨h1, .inr ⟨p0, k, ⟨q.w0, q.w4, q.w8, q.el⟩, h2⟩⟩

/-- The levels when their two memos are as they were or empty. -/
theorem Reps.reset (hD : DomL C) (h : Reps C m a) (hO : T64.Kept0 C [Region.tLINST, Region.tLSINST] m m') (e1 : ∀ q, LvOwn q → m' q = m q) (e2 : ∀ q, LsOwn q → m' q = m q)
    (e3 : ∀ q, IOwn q → m' q = m q) : Reps C m' a := by
  refine ⟨h.lv.frame hD e1, h.ls.frame hD (.refl _) e2, ?_, ?_, h.mi.frame hD h.ls.nin rfl (Nat.le_refl _) e3⟩
  · obtain ⟨f, h1, h2⟩ := h.ml
    rcases hO _ List.mem_cons_self f h1 with q | q
    · exact ⟨f, q, h2⟩
    · exact ⟨_, q, fun k hk => absurd rfl hk⟩
  · obtain ⟨f, h1, h2⟩ := h.mls
    rcases hO _ (List.mem_cons_of_mem _ List.mem_cons_self) f h1 with q | q
    · exact ⟨f, q, h2⟩
    · exact ⟨_, q, fun k hk => absurd rfl hk⟩
end

/-! ### The literals -/

theorem LitA.cut {a : NM.L2.Atoms} {N N' nb : Nat} {L : Nat → List Nat} {F : Nat → Bool} {B : Nat → List Nat} (h : LitA a N L nb F B) (hN : N' ≤ N) : LitA (cutN a N') N' L nb F B where
  nat x := ⟨fun q => (h.nat x).mp q.1, fun q => ⟨(h.nat x).mpr q, fun e => absurd e (by decide)⟩⟩
  natV := h.natV
  big x := ⟨fun q => ⟨((h.big x).mp q.1).1, q.2 rfl⟩, fun q => ⟨(h.big x).mpr ⟨q.1, by omega⟩, fun _ => q.2⟩⟩
  bigV x h1 h2 := h.bigV x h1 (by omega)
  str x := ⟨fun q => (h.str x).mp q.1, fun q => ⟨(h.str x).mpr q, fun e => absurd e (by decide)⟩⟩
  strV := h.strV
  byt x := ⟨fun q => (h.byt x).mp q.1, fun q => ⟨(h.byt x).mpr q, fun e => absurd e (by decide)⟩⟩
  bytV := h.bytV
  oth k x q := h.oth k x q.1

/-- The numbers that are kept have their limbs. -/
theorem BigC.kept {C : Ctx} {m m' : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (h : BigC C m N off L keep)
    (hk : Kept C off (fun i => (L i).length) (fun i => (bhash (L i)).toNat) keep N (limbs C m) m') : ∃ N', keep ≤ N' ∧ N' ≤ N ∧ BigC C m' N' off L keep := by
  obtain ⟨N', ⟨n1, n2⟩, h1, h2⟩ := hk
  have n0 := h1.n0
  refine ⟨N', by omega, n2, h1, fun i i1 i2 k x hx => ?_, fun i i1 i2 => h.sz i i1 (by omega), fun i j i1 i2 j1 j2 => h.dis i j i1 (by omega) j1 (by omega)⟩
  obtain ⟨y1, y2⟩ := h.el i i1 (by omega) k x hx
  have hl := (List.getElem?_eq_some_iff.mp hx).1
  have s1 : off (i + 1) = off i + ((L i).length + 1) / 2 * 2 := h1.step i i1 i2
  have s2 := off_mono h1.step (N' - (i + 1)) (i + 1) (by omega) (by omega)
  rw [show i + 1 + (N' - (i + 1)) = N' by omega] at s2
  have hp := h1.pool
  have e : BLA (off i + k) = 317827579904 + BitVec.ofNat 64 (4 * (off i + k)) := by
    apply BitVec.eq_of_toNat_eq
    have e : (317827579904 : W).toNat = 317827579904 := rfl
    rw [BLA_toNat (by omega), BitVec.toNat_add, BitVec.toNat_ofNat, e]; omega
  refine ⟨?_, y2⟩
  rw [e, h2 (off i + k) (by omega), limbs, ← e]; exact y1

/-! ### The words -/

theorem regOwn_num {q : W} (h : Region.RegOwn q) : (68719477760 ≤ q.toNat ∧ q.toNat < 68719477944) ∨ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 33) ∨
    (312995741696 + 2 ^ 29 ≤ q.toNat ∧ q.toNat < 312995741696 + 2 ^ 30) ∨ (148176371712 ≤ q.toNat ∧ q.toNat < 148178599936) ∨
    (68719481024 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (68719481216 ≤ q.toNat ∧ q.toNat < 68719481408) ∨ (68719481472 ≤ q.toNat ∧ q.toNat < 68719481984) ∨
    (68719483904 ≤ q.toNat ∧ q.toNat < 68719483968) ∨ (167503724544 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ (181732900864 ≤ q.toNat ∧ q.toNat < 188175351808) ∨
    (196765286400 ≤ q.toNat ∧ q.toNat < 224145702912) ∨ q.toNat = 68719479296 := by
  have e8 : Region.MP.toNat = 68719479296 := rfl
  obtain ⟨o1, o2, o3⟩ := Region.own4_lt (a := q)
  rcases h with (h | h | h | h | h | h | h | h) | h
  · unfold Region.isCtr at h; omega
  · subst h; exact .inl (by decide)
  · unfold Region.isRow at h; omega
  · unfold Region.isCache at h; omega
  · have := o1 h; omega
  · have := o2 h; omega
  · have := o3 h; omega
  · have := Region.allTabs_own h; omega
  · subst h; omega

/-- What the level store and the blobs keep in a reset. -/
theorem atom_sep {q : W} (h : LvOwn q ∨ LsOwn q ∨ IOwn q ∨ BlOwn q) : ¬ Region.RegOwn q ∧ ¬ BigOwn q := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e5 : nINST.d.toNat = 68719480960 := rfl
  have e6 : nINST.p.toNat = nINST.p.toNat := rfl
  have hn : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481024) ∨ (68719483008 ≤ q.toNat ∧ q.toNat < 68719483072) ∨
      q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352) ∨
      (153545080832 ≤ q.toNat ∧ q.toNat < 167503724544) ∨ (176901062656 ≤ q.toNat ∧ q.toNat < 179048546304) := by
    rcases h with h | h | h | h
    · unfold LvOwn T64.Own at h; omega
    · unfold LsOwn T8.Own at h; omega
    · have e7 : 162135015424 ≤ nINST.p.toNat ∧ nINST.p.toNat + 32 * 2 ^ 26 ≤ 167503724544 := by decide
      unfold IOwn T64.Own at h; omega
    · rcases h with h | h | h | h
      · omega
      · omega
      · have := ownL h; omega
      · omega
  exact ⟨fun c => by have := regOwn_num c; omega, fun c => by have := bigOwn_range c; omega⟩

/-- **The reset of a region, with the atoms.** -/
theorem region_reset_atoms {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {S : SPar} {a : NM.L2.Atoms} {nv nf ne : Nat} (hD : DomL C) (hB : DomB C)
    (h : Region.Pre C s.mem nv nf ne) (ha : RepsN C S s.mem a) (hf : DropOk s.ffi relName) (hst : KeepOk s.ffi Region.statName) (hX : ∀ s', X (nm [69, 114, 114]) 11 s') :
    wp (Nm.l_region_reset C) (fun _ s' => SameF s.ffi s'.ffi ∧ Region.Post C s.mem s'.mem ∧ (∃ N, S.keep ≤ N ∧ RepsN C S s'.mem (cutN a N)) ∧
      ∀ q, ¬ Region.RegOwn q → ¬ BigOwn q → s'.mem q = s.mem q) X s := by
  obtain ⟨h1, h2, N, off, L, nb, P, F, B, e, b1, b2, b3⟩ := ha
  refine (region_reset_big hD.reg hB h (kept_of_big b1) hf hst hX).imp ?_ fun _ _ _ q => q
  rintro _ s' ⟨r1, r2, r3, r4⟩
  have fr : ∀ q, (LvOwn q ∨ LsOwn q ∨ IOwn q ∨ BlOwn q) → s'.mem q = s.mem q := fun q hq => r4 q (atom_sep hq).1 (atom_sep hq).2
  obtain ⟨N', k1, k2, k3⟩ := BigC.kept b1 r3
  refine ⟨r1, r2, ⟨N', k1, ?_, fun p ps q => ?_, N', off, L, nb, P, F, B, e, k3, b2.frame hD.reg fun q hq => fr q (.inr (.inr (.inr hq))), LitA.cut b3 k2⟩, r4⟩
  · exact Reps.mix (b := cutN a N') (Reps.reset hD h1 r2.old (fun q hq => fr q (.inl hq)) (fun q hq => fr q (.inr (.inl hq))) fun q hq => fr q (.inr (.inr (.inl hq))))
  · exact NmL.mix (b := cutN a N') ((h2 p ps q).frame h1.n26 (.refl _) fun q hq => fr q (.inr (.inl hq.ls)))
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.region_reset_atoms
