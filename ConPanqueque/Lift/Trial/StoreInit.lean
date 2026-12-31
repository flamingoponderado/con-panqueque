import ConPanqueque.Lift.Trial.Stores

/-!
# Trial: the start state

`tab_new_wp`: what `tab_new` writes (`tabMem`).  `tabMem_two`: a new table with 4-byte slots is a
pair of areas (`Two`).  `Stores.init`: two empty tables and the three counters are the empty
stores.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat slot4 slot4_toNat align8_toNat ld32_congr Apart
  Buf Two ZeroFrom IdxAt addK)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open ConPanqueque.Lift.Model
open NM.L2 (VRec FRec FW FCell FRep FarOK farL)

variable {σ : Type}

def TABP : W := 68719476832
def TABB : W := 153545080832

/-- Where the next table goes. -/
def tabP (m : W → W) : W := if m TABP = 0 then TABB else m TABP

/-- What `tab_new` writes. -/
def tabMem (m : W → W) (d ib mb sh : W) : W → W :=
  let p := tabP m
  let sz : W := (1 : W) <<< (mb + sh).toNat
  upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 m d p) (d + BitVec.ofNat 64 40) (p + sz)) TABP (p + sz + sz))
    (d + BitVec.ofNat 64 8) (64 - ib)) (d + BitVec.ofNat 64 16) (p + (1 : W) <<< (ib + sh).toNat)) (d + BitVec.ofNat 64 24) 0)
    (d + BitVec.ofNat 64 32) ((1 : W) <<< (ib - 1).toNat)) (d + BitVec.ofNat 64 48) (ib ||| mb <<< (8 : Nat))) (d + BitVec.ofNat 64 56) ib

theorem tab_new_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d ib mb sh : W}
    (hT : C.dom TABP = true) (hd : ∀ k : Nat, k < 8 → C.dom (d + BitVec.ofNat 64 (8 * k)) = true)
    (h1 : (mb + sh).toNat < 64) (h2 : (ib + sh).toNat < 64) (h3 : (ib - 1).toNat < 64)
    (hroom : ¬ (264140488704 : W) < tabP s.mem + (1 : W) <<< (mb + sh).toNat + (1 : W) <<< (mb + sh).toNat) :
    wp (Nm.l_tab_new C d ib mb sh)
      (fun _ s' => s' = { s with mem := tabMem s.mem d ib mb sh }) X s := by
  have d0 : C.dom d = true := by simpa using hd 0 (by decide)
  have d1 : C.dom (d + 8) = true := hd 1 (by decide)
  have d2 : C.dom (d + 16) = true := hd 2 (by decide)
  have d3 : C.dom (d + 24) = true := hd 3 (by decide)
  have d4 : C.dom (d + 32) = true := hd 4 (by decide)
  have d5 : C.dom (d + 40) = true := hd 5 (by decide)
  have d6 : C.dom (d + 48) = true := hd 6 (by decide)
  have d7 : C.dom (d + 56) = true := hd 7 (by decide)
  show wp (Nm.s_tab_new C d ib mb sh).1 _ _ _
  dsimp only [Nm.s_tab_new]
  refine wp_ev (a := s.mem TABP) (by show ld64 C s.mem TABP = _; rw [ld64, ite_eq_left hT]) ?_
  refine wp_retS (wp_seqM (fun vs s' => vs = [tabP s.mem, d, ib, mb, sh] ∧ s' = s) ?_ ?_)
  · unfold tabP
    split
    · exact wp_pure ⟨rfl, rfl⟩
    · exact wp_pure ⟨rfl, rfl⟩
  · rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right hroom]
    refine wp_st64 d0 (wp_st64 d5 (wp_st64 hT (wp_st64 d1 (wp_st64 d2 (wp_st64 d3 (wp_st64 d4
      (wp_st64 d6 (wp_st64 d7 (wp_pure ?_)))))))))
    rfl

/-- Outside the descriptor and the table pointer nothing changes. -/
theorem tabMem_ne {m : W → W} {d ib mb sh a : W} (hf : d.toNat + 64 < 2 ^ 64)
    (h : a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) (hT : a ≠ TABP) :
    tabMem m d ib mb sh a = m a := by
  have k : ∀ j : Nat, j < 64 → a ≠ d + BitVec.ofNat 64 j := fun j hj =>
    ne_of_toNat (by rw [addK d j (by omega)]; omega)
  have k0 : a ≠ d := ne_of_toNat (by omega)
  simp only [tabMem]
  rw [upd1_ne _ _ (k 56 (by decide)), upd1_ne _ _ (k 48 (by decide)), upd1_ne _ _ (k 32 (by decide)),
    upd1_ne _ _ (k 24 (by decide)), upd1_ne _ _ (k 16 (by decide)), upd1_ne _ _ (k 8 (by decide)),
    upd1_ne _ _ hT, upd1_ne _ _ (k 40 (by decide)), upd1_ne _ _ k0]

theorem tabMem_ptr {m : W → W} {d ib mb sh : W} (hf : d.toNat + 64 < 2 ^ 64)
    (h : TABP.toNat < d.toNat ∨ d.toNat + 64 ≤ TABP.toNat) :
    tabMem m d ib mb sh TABP = tabP m + (1 : W) <<< (mb + sh).toNat + (1 : W) <<< (mb + sh).toNat := by
  have k : ∀ j : Nat, j < 64 → TABP ≠ d + BitVec.ofNat 64 j := fun j hj =>
    ne_of_toNat (by rw [addK d j (by omega)]; omega)
  simp only [tabMem]
  rw [upd1_ne _ _ (k 56 (by decide)), upd1_ne _ _ (k 48 (by decide)), upd1_ne _ _ (k 32 (by decide)),
    upd1_ne _ _ (k 24 (by decide)), upd1_ne _ _ (k 16 (by decide)), upd1_ne _ _ (k 8 (by decide)),
    upd1_self]

/-- **A new table of 2^16 slots of 4 bytes, with room for 2^28.** -/
theorem tabMem_two {C : Ctx} {m : W → W} {d p : W} (hp : tabP m = p)
    (hal : p.toNat % 8 = 0) (hda : d.toNat % 8 = 0) (hdT : d.toNat + 64 ≤ p.toNat)
    (hTd : TABP.toNat < d.toNat) (hfit : p.toNat + 2 ^ 31 < 2 ^ 64)
    (hd : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true)
    (hb : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 2 ^ 31 →
      C.dom a = true ∧ m a = 0) :
    Two C (tabMem m d 16 28 2) d p (p + 1073741824) 16 28 ∧
      ZeroFrom (tabMem m d 16 28 2) p 0 28 ∧ tabMem m d 16 28 2 (d + 24) = 0 := by
  have hnb : (p + 1073741824).toNat = p.toNat + 2 ^ 30 := addK p 1073741824 (by omega)
  have k : ∀ i j : Nat, i < 64 → j < 64 → i ≠ j → d + BitVec.ofNat 64 i ≠ d + BitVec.ofNat 64 j :=
    fun i j hi hj hij => ne_of_toNat (by rw [addK d i (by omega), addK d j (by omega)]; omega)
  have kT : ∀ i : Nat, i < 64 → d + BitVec.ofNat 64 i ≠ TABP := fun i hi =>
    ne_of_toNat (by rw [addK d i (by omega)]; omega)
  have k0 : ∀ i : Nat, 0 < i → i < 64 → d ≠ d + BitVec.ofNat 64 i := fun i h0 hi =>
    ne_of_toNat (by rw [addK d i (by omega)]; omega)
  have hz : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 2 ^ 31 →
      tabMem m d 16 28 2 a = 0 := fun a a1 a2 a3 => by
    rw [tabMem_ne (by omega) (by omega) (ne_of_toNat (by omega))]; exact (hb a a1 a2 a3).2
  have v0 : tabMem m d 16 28 2 d = p := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k0 56 (by decide) (by decide)), upd1_ne _ _ (k0 48 (by decide) (by decide)),
      upd1_ne _ _ (k0 32 (by decide) (by decide)), upd1_ne _ _ (k0 24 (by decide) (by decide)),
      upd1_ne _ _ (k0 16 (by decide) (by decide)), upd1_ne _ _ (k0 8 (by decide) (by decide)),
      upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (k0 40 (by decide) (by decide)), upd1_self, hp]
  have v8 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 8) = 48 := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k 8 56 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 8 48 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 8 32 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 8 24 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 8 16 (by decide) (by decide) (by decide)), upd1_self]
    rfl
  have v16 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 16) = p + 262144 := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k 16 56 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 16 48 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 16 32 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 16 24 (by decide) (by decide) (by decide)), upd1_self, hp]
    rfl
  have v24 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 24) = 0 := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k 24 56 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 24 48 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 24 32 (by decide) (by decide) (by decide)), upd1_self]
  have v32 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 32) = 32768 := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k 32 56 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 32 48 (by decide) (by decide) (by decide)), upd1_self]
    rfl
  have v40 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 40) = p + 1073741824 := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k 40 56 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 40 48 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 40 32 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 40 24 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 40 16 (by decide) (by decide) (by decide)),
      upd1_ne _ _ (k 40 8 (by decide) (by decide) (by decide)), upd1_ne _ _ (kT 40 (by decide)),
      upd1_self, hp]
    rfl
  have v48 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 48) = 7184 := by
    simp only [tabMem]
    rw [upd1_ne _ _ (k 48 56 (by decide) (by decide) (by decide)), upd1_self]
    rfl
  have v56 : tabMem m d 16 28 2 (d + BitVec.ofNat 64 56) = 16 := by simp only [tabMem]; rw [upd1_self]
  refine ⟨?_, fun a a1 a2 a3 => hz a a1 (by omega) (by omega), v24⟩
  exact {
    lo := by decide
    le := by decide
    cap_le := by decide
    b1 := ⟨hal, by omega, fun a a1 a2 a3 => (hb a a1 a2 (by omega)).1⟩
    b2 := ⟨by omega, by omega, fun a a1 a2 a3 => (hb a a1 (by omega) (by omega)).1⟩
    ap := by simp only [Apart]; omega
    db := by simp only [Apart]; omega
    dn := by simp only [Apart]; omega
    d_al := hda
    d_fits := by omega
    d_dom := hd
    p0 := v0
    p1 := v8
    p2 := v16
    p4 := v32
    p5 := v40
    p6 := by rw [show d + 48 = d + BitVec.ofNat 64 48 from rfl, v48]; rfl
    p7 := v56
    z1 := fun a a1 a2 a3 => hz a a1 (by omega) (by omega)
    z2 := fun a a1 a2 a3 => hz a a1 (by omega) (by omega) }

/-! ### The empty stores -/

def noCells : Array FCell := #[⟨0, 0, 0, 0⟩]

theorem noCells_get {c : Nat} {x : FCell} (h : noCells[c]? = some x) : c = 0 := by
  have := (Array.getElem?_eq_some_iff.mp h).1
  simp only [noCells, List.size_toArray, List.length_singleton] at this; omega

theorem noCells_ok : FarOK noCells where
  pos := by decide
  dec := fun c x h h0 => absurd (noCells_get h) (by omega)
  len := fun c x h h0 => absurd (noCells_get h) (by omega)
  jump := fun c x h h0 => absurd (noCells_get h) (by omega)
  uniq := fun a b x y h _ h0 => absurd (noCells_get h) (by omega)

def valSt0 (b nb : W) (bits : Nat) : ValSt :=
  ⟨b, nb, bits, 28, 2 ^ 27 + 1, 2 ^ 28 + 1, List.replicate (2 ^ bits) none, fun _ => .app 0 []⟩
def frSt0 (b nb : W) (bits : Nat) : FrSt :=
  ⟨b, nb, bits, 28, 2147483649, [], List.replicate (2 ^ bits) none, fun _ => ⟨0, 0, 0, []⟩⟩

/-- **Two empty tables and the counters are the empty stores.** -/
theorem Stores.init {C : Ctx} {m : W → W} {I : IdMap} {fs : NM.L2.State} {bv nv bf nf : W} {nn x y : Nat}
    (dv : DomV C) (df : DomF C) (tv : Two C m VT bv nv x 28) (tf : Two C m FT bf nf y 28)
    (zv : ZeroFrom m bv 0 28) (zf : ZeroFrom m bf 0 28)
    (l1 : LayV bv 28) (l2 : LayV nv 28) (l3 : LayF bf 28) (l4 : LayF nf 28)
    (cv : m (VT + 24) = 0) (cf : m (FT + 24) = 0) (hvn : m VN = 134217729) (hsp : m SPP = 268435457)
    (hfw : m FWP = 2147483649)
    (hsep : ∀ a, AreaV (valSt0 bv nv x) a → ¬ AreaF (frSt0 bf nf y) a)
    (hN : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32)
    (hNi : ∀ n n', n < nn → n' < nn → I.N n = I.N n' → n = n') (hT0 : ∀ n f, I.T n f = 0)
    (hvals : fs.vals = #[.none]) (hframes : fs.frames = #[]) :
    Stores C m I (valSt0 bv nv x) (frSt0 bf nf y) noCells nn fs := by
  have hl : ∀ k : Nat, OA.load (List.replicate k (none : Option W)) = 0 := OA.load_replicate
  have hx := tv.lo; have hx2 := tv.le; have hy := tf.lo; have hy2 := tf.le
  have ev : ∀ v r, 0 < v → fs.vals[v]? ≠ some r := fun v r h0 h => by
    rw [hvals] at h
    have := (Array.getElem?_eq_some_iff.mp h).1
    simp only [List.size_toArray, List.length_singleton] at this; omega
  have sv : fs.vals.size = 1 := by rw [hvals]; rfl
  have sf : fs.frames.size = 0 := by rw [hframes]; rfl
  have ef : ∀ f : Nat, ∀ r, fs.frames[f]? ≠ some r := fun f r h => by
    have := (Array.getElem?_eq_some_iff.mp h).1; omega
  exact {
    val := {
      dom := dv
      lb := l1
      lnb := l2
      two := tv
      idx := tv.empty zv _
      inv := OA.Inv.empty (Nat.two_pow_pos _) fun k => homeV_lt (bits := x) (by omega) k
      nxt := hvn
      n0 := by simp only [valSt0]; omega
      n1 := by simp only [valSt0]; omega
      spw := hsp
      sp0 := by simp only [valSt0]; omega
      sp1 := by simp only [valSt0]; omega
      cnt := by rw [cv]; simp only [valSt0, Nat.add_sub_cancel_left, Nat.sub_self]; rfl
      room := by simp only [valSt0]; exact hl _
      ids := fun i => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun h => by
        simp only [valSt0] at h; omega⟩
      rows := fun i i1 i2 => by simp only [valSt0] at i2; omega }
    sv := by
      simp only [SlackV, valSt0, Nat.add_sub_cancel_left, Nat.sub_self]; exact Nat.two_pow_pos _
    fra := {
      dom := df
      lb := l3
      lnb := l4
      two := tf
      idx := tf.empty zf _
      inv := OA.Inv.empty (Nat.two_pow_pos _) fun k => homeF_lt (bits := y) (by omega) k
      nxt := hfw
      n1 := by simp only [frSt0]; omega
      chain := rfl
      cnt := cf
      room := hl _
      mem := fun i => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun h => nomatch h⟩
      rows := fun i hi => nomatch hi }
    sf := by simp only [SlackF, frSt0, List.length_nil]; exact Nat.two_pow_pos _
    sep := hsep
    vf := {
      v0 := by rw [hvals]; rfl
      ids := ⟨fun v h0 h => by omega, fun v h0 h => by omega, fun v v' h0 h h' => by omega,
        fun f h => by omega, fun f f' h => by omega, hN, hNi⟩
      lt := fun v h0 h => by omega
      rng := fun v r h0 h => absurd h (ev v r h0)
      row := fun v r h0 h => absurd h (ev v r h0)
      all := fun i i1 i2 => by simp only [valSt0] at i2; omega
      tys := fun n f q => absurd (hT0 n f) q }
    ff := {
      csz := by decide
      far := noCells_ok
      len := by rw [sf]; rfl
      idF := fun f i h => by simp only [frSt0, List.getElem?_nil] at h; exact nomatch h
      ok := fun f r h => absurd h (ef f r)
      row := fun f r h => absurd h (ef f r) } }

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.tab_new_wp
