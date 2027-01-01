import ConPanqueque.Lift.Checker.LvlList
import ConPanqueque.Lift.Checker.LvlNames
import ConPanqueque.Lift.Checker.LitStore

/-!
# `lsinst`, and the level services

**`lsinst_wp`**; **`lvlSvc`**: the level functions of the program are the services the evaluator asks for.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms AtomOps)

variable {σ : Type}

theorem Fd_lsinst {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [108, 115, 105, 110, 115, 116]) [a0, a1] = Nm.l_lsinst C a0 a1 := by
  unfold Fd; rw [Nm.F_lsinst h]; rfl

/-- The words of the level store. -/
def LvA (q : W) : Prop := LiOwn q ∨ LsOwn q ∨ T64.Own nLSINST.d nLSINST.p 26 q ∨ T64.Own nINST.d nINST.p 26 q

theorem LvA.num {q : W} (h : LvA q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
    (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e5 : nLINST.d.toNat = 68719481024 := rfl
  have e6 : nLINST.p.toNat = 167503724544 := rfl
  have e7 : nLSINST.d.toNat = 68719481088 := rfl
  have e8 : nLSINST.p.toNat = 169651208192 := rfl
  have e9 : nINST.d.toNat = 68719480960 := rfl
  have e10 : nINST.p.toNat = 163208757248 := rfl
  unfold LvA LiOwn LvOwn LsOwn T64.Own T8.Own at h; omega

theorem LiOwn.nls {q : W} (h : LiOwn q) : ¬ LsOwn q ∧ ¬ T64.Own nLSINST.d nLSINST.p 26 q :=
  h.elim (fun c => ⟨c.sep.1, c.sep.2.2⟩) fun c => ⟨(LiT.sep c).1, (LiT.sep c).2.2⟩

theorem LsT.sep {q : W} (h : T64.Own nLSINST.d nLSINST.p 26 q) : ¬ LsOwn q := by
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e7 : nLSINST.d.toNat = 68719481088 := rfl
  have e8 : nLSINST.p.toNat = 169651208192 := rfl
  unfold LsOwn; unfold T64.Own at h; unfold T8.Own; omega

theorem IOwn.lv {q : W} (h : IOwn q) : LvA q := h.elim (fun c => .inr (.inl (.inr (.inl (by omega))))) fun c => .inr (.inr (.inr c))

theorem IOwn.nll {q : W} (h : IOwn q) : ¬ LlOwn q := by
  have e3 : nINST.d.toNat = 68719480960 := rfl
  have e4 : nINST.p.toNat = 163208757248 := rfl
  intro c
  unfold IOwn T64.Own at h
  rcases c with c | c | c | c
  · omega
  · omega
  · omega
  · have := LLt c; omega

/-- Nothing of the store changes. -/
theorem Reps.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : Reps C m a) (e : ∀ q, LvA q → m' q = m q) : Reps C m' a :=
  ⟨h.lv.frame hD fun q c => e q (.inl (.inl c)), h.ls.frame hD (.refl _) fun q c => e q (.inr (.inl c)),
    h.ml.frame hD (.refl _) fun q c => e q (.inl (.inr c)), h.mls.frame hD (.refl _) fun q c => e q (.inr (.inr (.inl c))),
    h.mi.frame hD h.ls.nin rfl (Nat.le_refl _) fun q c => e q c.lv⟩

/-- The levels do not see a new list. -/
theorem LvRep.push {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) (V : List Level) : LvRep C m (pushLs a V) := by
  obtain ⟨r, f, r0, h1, h2⟩ := h.ex
  exact ⟨h.cnt, h.pos, h.cap, h.zero, h.name, r, f, r0, fun j hj => ⟨(h1 j hj).w0, (h1 j hj).w4, (h1 j hj).w8, (h1 j hj).f4, (h1 j hj).fp, (h1 j hj).fz⟩, h2⟩

theorem Insts.move {C : Ctx} {m m' : W → W} {a a' : Atoms} {r r' : Nat → LsK} (h : Insts C m a r) (hx : a.Ext a') (hn : a'.nin = a.nin)
    (hr : ∀ j, j < a.nls → r' j = r j) (e : ∀ q, ¬ LlOwn q → m' q = m q) : Insts C m' a' r' := by
  have hc := h.cap
  have nT : ∀ q : W, 93415538688 ≤ q.toNat → q.toNat < 94489280512 → ¬ LlOwn q := fun q q1 q2 c => by
    rcases c with c | c | c | c
    · omega
    · omega
    · omega
    · have := LLt c; omega
  refine ⟨((e _ fun c => ?_).trans h.cnt).trans (by rw [hn]), by rw [hn]; exact h.pos, by rw [hn]; exact h.cap, (hx.inst 0 h.pos).trans h.id, fun i i0 i1 => ?_⟩
  · have e0 : (68719476776 : W).toNat = 68719476776 := rfl
    rcases c with c | c | c | c
    · omega
    · omega
    · omega
    · have := LLt c; omega
  · rw [hn] at i1
    obtain ⟨p, u, g1, g2, g3, g4, g5, g6, g7⟩ := h.rows i i0 i1
    obtain ⟨q0, q4⟩ := INA_toNat (i := i) (by omega)
    have e32 : ∀ b : W, b.toNat % 4 = 0 → 93415538688 ≤ b.toNat → b.toNat < 94489280512 → ld32 C m' b = ld32 C m b := fun b b1 b2 b3 =>
      ld32_congr b1 (e _ (nT _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)))
    refine ⟨p, u, (e32 _ (by omega) (by omega) (by omega)).trans g1, (e32 _ (by omega) (by omega) (by omega)).trans g2,
      Nat.lt_of_lt_of_le g3 hx.nls, Nat.lt_of_lt_of_le g4 hx.nls, by rw [hr p g3]; exact g5, by rw [hr u g4]; exact g6, ?_⟩
    rw [hr p g3, hx.inst i i1, hx.lvls u g4, hx.name]; exact g7

/-- What `lsinst` leaves; `b`: the top of the scratch stack. -/
def LsiPost (C : Ctx) (a : Atoms) (l : Nat) (V : List Level) (b : W) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ ∃ j a', addLs a l V = (j, a') ∧ w = nw j ∧ Reps C s'.mem a' ∧ s'.mem GSS = b ∧ Keep C b s.mem s'.mem ∧
    (∀ q, ¬ LvA q → ¬ (AreaT q ∧ q.toNat % 8 = 0) → q ≠ GSS → s'.mem q = s.mem q) ∧ ∀ p ps, NmL C s.mem a p ps → NmL C s'.mem a' p ps

theorem subst_go_out {n : Name} : ∀ {ps : List Name} (us : List Level), n ∉ ps → Level.subst.go ps us n = .param n
  | [], us, _ => by cases us <;> rfl
  | _ :: _, [], _ => rfl
  | p :: ps, u :: us, h => by
    rw [Level.subst.go, ite_eq_right fun e => h (by rw [e]; exact List.mem_cons_self)]
    exact subst_go_out us fun q => h (List.mem_cons_of_mem _ q)

/-- An unflagged list stays as it is. -/
theorem lsinst_same {C : Ctx} {m : W → W} {a : Atoms} {r : Nat → LsK} {P : Nat} (hl : Lists C m a r P) (hi : Insts C m a r) {l i : Nat}
    (h1 : l < a.nls) (h2 : i < a.nin) (h3 : (if (r l).nm then (0 : W) else bitL (a.lvls l)) = 0) : (a.lvls l).map (atI a i) = a.lvls l := by
  have id' : ∀ {L : List Level}, (∀ x ∈ L, atI a i x = x) → L.map (atI a i) = L := fun {L} h => by
    conv => rhs; rw [← List.map_id L]
    exact List.map_congr_left h
  rcases hl.den l h1 with ⟨g1, -, -⟩ | ⟨-, p, g2, -, g3⟩
  · refine id' fun x hx => atI_noParam a i ?_
    rw [g1] at h3
    unfold bitL at h3
    cases hb : (a.lvls l).any Level.hasParam with
    | true =>
      have h3 : (if (a.lvls l).any Level.hasParam then (1 : W) else 0) = 0 := h3
      rw [hb] at h3; exact absurd h3 (by decide)
    | false =>
      have := List.any_eq_false.mp hb x hx
      cases hx : x.hasParam with
      | false => rfl
      | true => exact absurd hx this
  · refine id' fun x hx => ?_
    rw [g3] at hx
    obtain rfl := (List.mem_replicate.mp hx).2
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · unfold atI; rw [hi.id]; rfl
    · obtain ⟨p', u, -, -, -, -, -, -, g7⟩ := hi.rows i i0 h2
      unfold atI; rw [g7]
      refine subst_go_out _ fun q => ?_
      obtain ⟨z, -, hz⟩ := List.mem_map.mp q
      exact g2 z hz

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem lsinst_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {s : St σ} {a : Atoms} {l i : Nat} {b : W} (h : Reps C s.mem a) (hl : l < a.nls) (hi : i < a.nin) (hf : DropOk s.ffi relName)
    (hb : TopOK b) (hss : s.mem GSS = b) :
    wp (Nm.l_lsinst C (nw l) (nw i)) (LsiPost C a l ((a.lvls l).map (atI a i)) b s) X s := by
  obtain ⟨c1, c2⟩ := h.nl
  have hok := h.lv.ok
  obtain ⟨r, P, hP, h26, L1, L2⟩ := h.ls
  have hcap := L1.cap
  have hself : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → (a.lvls l).map (atI a i) = a.lvls l →
      LsiPost C a l ((a.lvls l).map (atI a i)) b s (nw l) s' := fun s' e1 e2 e =>
    ⟨by rw [e2]; exact .refl _, l, a, by unfold addLs; rw [ite_eq_left e], rfl, by rw [e1]; exact h, by rw [e1]; exact hss,
      by rw [e1]; exact fun _ _ _ _ => rfl, fun q _ _ _ => by rw [e1], by rw [e1]; exact fun _ _ q => q⟩
  have rl := L1.rows l hl
  have rml := L1.room l hl
  unfold Nm.l_lsinst
  show wp (Nm.s_lsinst C _ _).1 _ _ _
  dsimp only [Nm.s_lsinst]
  refine wp_ite (fun q => wp_pure (hself s rfl rfl ?_)) fun hi0 => ?_
  · obtain rfl : i = 0 := nw_inj (by omega) (by decide) q
    have : ∀ L ∈ a.lvls l, atI a 0 L = id L := fun L _ => by unfold atI; rw [L2.id]; exact subst_nil _
    rw [List.map_congr_left this, List.map_id]
  refine wp_ev (a := if (r l).nm then 0 else bitL (a.lvls l)) (by exact (rl.bytes (by omega)).1)
    (wp_ite (fun q => wp_pure (hself s rfl rfl (lsinst_same L1 L2 hl hi q))) fun hp => ?_)
  -- a list of levels
  obtain ⟨hnm, hx1, hx2⟩ : (r l).nm = false ∧ (∀ x ∈ (r l).l, x < a.nl) ∧ a.lvls l = (r l).l.map a.lvl := by
    rcases L1.den l hl with h | h
    · exact h
    · rw [h.1] at hp; exact absurd rfl hp
  obtain ⟨V, hV⟩ : ∃ V, V = (a.lvls l).map (atI a i) := ⟨_, rfl⟩
  rw [← hV]
  have hVl : V.length = (r l).l.length := by rw [hV, hx2, List.length_map, List.length_map]
  have hn0 : 0 < (r l).l.length := by
    refine List.length_pos_iff.mpr fun q => hp ?_
    rw [hnm, hx2, q]; rfl
  obtain ⟨f, m1, m2⟩ := h.mls
  have kn : (pair (nw i) (nw l + 1)).toNat = i * 2 ^ 32 + (l + 1) := by
    rw [nw_succ (by omega), pair_toNat (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega), nw_toNat (by omega), nw_toNat (by omega)]
  have k0 : pair (nw i) (nw l + 1) ≠ 0 := fun q => by
    rw [q] at kn; have e : (0 : W).toNat = 0 := rfl; omega
  refine wp_retS ?_
  refine wp_call ((T64.tab_get_wp (s := s.dec) (layLSI hD) m1 k0).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w ⟨m0, k1, f0⟩ ⟨rfl, e1, e2⟩
  obtain rfl : m0 = s.mem := e1
  obtain rfl : f0 = s.ffi := e2
  refine wp_ite (fun hw => ?_) fun hw => wp_pure ?_
  case refine_2 =>
    obtain ⟨i', l', j, g1, g2, g3, g4, g5, g6, xs, g7, g8⟩ := m2 _ hw
    have hk := congrArg BitVec.toNat g4
    rw [kn, nw_succ (by omega), pair_toNat (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega), nw_toNat (by omega), nw_toNat (by omega)] at hk
    obtain ⟨rfl, rfl⟩ : i = i' ∧ l = l' := by omega
    refine ⟨.refl _, j, a, ?_, ?_, h, hss, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ q => q⟩
    · have hjV : a.lvls j = V := g6.trans hV.symm
      unfold addLs
      split
      · rename_i e; rw [L1.inj l j hl g3 (e.symm.trans hjV.symm)]
      · rw [show V = xs.map a.lvl from hjV.symm.trans g8, addLvlL_stored xs hok g7]
        exact putLvls_stored L1.inj g3 g8
    · show f _ - 1 = _
      rw [g5]; exact BitVec.add_sub_cancel _ _
  obtain ⟨n, hn⟩ : ∃ n, n = (r l).l.length := ⟨_, rfl⟩
  have cS : C.dom GSS = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  have b1 := hb.lo; have b2 := hb.hi; have b3 := hb.al
  have s1 : SSBn = 143881404416 := rfl
  have s2 : SSE = 148176367616 := rfl
  have hGS : GSS.toNat = 68719477760 := rfl
  have hn28 : n < 2 ^ 28 := by omega
  refine wp_ev (a := nw n) (by rw [hn]; exact rl.w4) (wp_ev (a := b) (by show ld64 C s.mem GSS = _; rw [ld64, ite_eq_left cS, hss]) ?_)
  have hbn : b + nw n <<< (2 : Nat) = slot4 b n := by rw [off4_shl (by omega)]; rfl
  have hbs : ∀ k, k ≤ n → (slot4 b k).toNat = b.toNat + 4 * k := fun k hk => slot4_toNat (n := n) (by omega) hk
  rw [hbn]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hend : b.toNat + 4 * n ≤ 148176367616 := by
    have q : ¬ (148176367616 : W).toNat < (slot4 b n).toNat := q
    rw [hbs n (Nat.le_refl _), show (148176367616 : W).toNat = 148176367616 from rfl] at q; omega
  clear q
  refine wp_st64 cS (wp_popS ?_)
  obtain ⟨n0, hn0'⟩ : ∃ n0, n0 = upd1 s.mem GSS (slot4 b n) := ⟨_, rfl⟩
  rw [show upd1 (St.mem ⟨s.mem, k1, s.ffi⟩) 68719477760 (slot4 b n) = n0 from hn0'.symm]
  have hAG : ∀ q, LvA q → q ≠ GSS ∧ ¬ (143881404416 ≤ q.toNat ∧ q.toNat < 148176371712) := fun q c => by
    have := c.num; exact ⟨ne_of_toNat (by omega), by omega⟩
  -- the loop
  refine wp_seqI (fun vs s' => ∃ xs a1, addLvlL V a = (xs, a1) ∧ vs = [nw n, b, nw n, f (pair (nw i) (nw l + 1)), pair (nw i) (nw l + 1), nw l, nw i] ∧
    SameF s.ffi s'.ffi ∧ Reps C s'.mem a1 ∧ ArgsAt C s'.mem b (xs.map nw) ∧ xs.length = n ∧ s'.mem GSS = slot4 b n ∧ Keep C b s.mem s'.mem ∧
    ∀ q, ¬ LiOwn q → ¬ (AreaT q ∧ q.toNat % 8 = 0) → q ≠ GSS → s'.mem q = s.mem q) ?_ ?_
  · refine wp_while (fun vs s' => ∃ k xs a1, k ≤ n ∧ addLvlL (V.take k) a = (xs, a1) ∧
      vs = [nw k, b, nw n, f (pair (nw i) (nw l + 1)), pair (nw i) (nw l + 1), nw l, nw i] ∧
      SameF s.ffi s'.ffi ∧ Reps C s'.mem a1 ∧ (∀ (t : Nat) x, xs[t]? = some x → ld32 C s'.mem (slot4 b t) = some (nw x)) ∧ xs.length = k ∧
      s'.mem GSS = slot4 b n ∧ Keep C b s.mem s'.mem ∧ ∀ q, ¬ LiOwn q → ¬ (AreaT q ∧ q.toNat % 8 = 0) → q ≠ GSS → s'.mem q = s.mem q) ?_
      ⟨0, [], a, Nat.zero_le _, rfl, rfl, .refl _, h.frame hD fun q c => ?_, fun _ _ q => (nomatch q), rfl, ?_, fun q q1 q2 q3 => ?_, fun q _ _ q3 => ?_⟩
    · rintro vs s1 ⟨k, xs, a1, hk, hadd, rfl, hf1, hr1, hbuf, hlen, hg1, hkp, hfr⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hlt : (nw k < nw n) ↔ k < n := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
      refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
      · have hk' : k = n := by
          by_cases c : k < n
          · rw [ite_eq_left (hlt.mpr c)] at q; exact absurd q (by decide)
          · omega
        subst hk'
        rw [List.take_of_length_le (by omega)] at hadd
        refine ⟨xs, a1, hadd, rfl, hf1, hr1, ⟨b3, by rw [List.length_map]; omega, fun t x hx => ?_⟩, hlen, hg1, hkp, hfr⟩
        rw [List.getElem?_map] at hx
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact hbuf t y hy
      have hk' : k < n := by
        by_cases c : k < n
        · exact c
        · rw [ite_eq_right (fun z => c (hlt.mp z))] at q; exact absurd rfl q
      clear q
      obtain ⟨z, hz⟩ : ∃ z, (r l).l[k]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hz1 := hx1 z (List.mem_of_getElem? hz)
      have hVk : V[k]? = some (atI a i (a.lvl z)) := by rw [hV, hx2, List.getElem?_map, List.getElem?_map, hz]; rfl
      have htk : V.take (k + 1) = V.take k ++ [atI a i (a.lvl z)] := by rw [List.take_add_one, hVk]; rfl
      obtain ⟨e0, e4, e8⟩ := LLA_toNat (j := l) (by omega)
      have eo := LEA_toNat (o := (r l).off + k) (by omega)
      have o32 : ∀ q : W, q.toNat % 4 = 0 → 91268055040 ≤ q.toNat → q.toNat < 94489280512 → ld32 C s1.mem q = ld32 C s.mem q := fun q q1 q2 q3 => by
        have := align8_toNat q
        refine ld32_congr q1 (hfr _ (fun c => c.nls.1 (.inr (.inl (by omega)))) (fun c => ?_) (ne_of_toNat (by omega)))
        have c1 := c.1.1; omega
      have el : 92341796864 + (nw (r l).off + nw k) <<< (2 : Nat) = LEA ((r l).off + k) := by
        have : nw (r l).off + nw k = nw ((r l).off + k) := by
          apply BitVec.eq_of_toNat_eq
          simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; rfl
      refine wp_ev (a := nw (r l).off) (by show ld32 C s1.mem (LLA l) = _; rw [o32 _ (by omega) (by omega) (by omega)]; exact rl.w0) ?_
      refine wp_ev (a := nw z) (by show ld32 C s1.mem (92341796864 + (nw (r l).off + nw k) <<< (2 : Nat)) = _; rw [el, o32 _ (by omega) (by omega) (by omega)]; exact (rl.el k z hz).1) ?_
      have sp := addLvlL_spec (V.take k) hok
      rw [hadd] at sp
      obtain ⟨x1, -, -, -⟩ := sp
      have x1 : LExt a a1 := x1
      have hLz : atI a1 i (a1.lvl z) = atI a i (a.lvl z) := by rw [x1.ext.lvl z hz1, atI_ext x1.ext hi]
      rw [Fd_linst hctx]
      refine wp_call ((linst_wp hctx hD hX _ s1.dec.dec a1 z i hr1 (Nat.lt_of_lt_of_le hz1 x1.ext.nl) (Nat.lt_of_lt_of_le hi x1.ext.nin) (hf.same hf1)
        (Nat.lt_succ_self _)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s3 ⟨hf3, j, a3, p1, rfl, p3, p4⟩
      rw [hLz] at p1
      have p4 : ∀ q, ¬ LiOwn q → s3.mem q = s1.mem q := p4
      have hsk := hbs k (by omega)
      have hdk : C.dom (align8 (slot4 b k)) = true := by
        have := align8_toNat (slot4 b k); exact hD.ss _ (by omega) (by omega) (by omega)
      obtain ⟨n1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s3.mem) (a := slot4 b k) (nw j) (by omega) hdk
      have hak := align8_toNat (slot4 b k)
      have T3 : ∀ q : W, 143881404416 ≤ q.toNat → q.toNat < 148176371712 → s3.mem q = s1.mem q := fun q q1 q2 =>
        p4 q fun c => (hAG q (.inl c)).2 ⟨q1, q2⟩
      have T32 : ∀ q : W, q.toNat % 4 = 0 → 143881404416 ≤ q.toNat → q.toNat < 148176371712 → ld32 C s3.mem q = ld32 C s1.mem q := fun q q0 q1 q2 => by
        have := align8_toNat q; exact ld32_congr q0 (T3 _ (by omega) (by omega))
      have hbk : b + nw k <<< (2 : Nat) = slot4 b k := by rw [off4_shl (by omega)]; rfl
      refine wp_upd (m := n1) (by show st32 C s3.mem (b + nw k <<< (2 : Nat)) (nw j) = _; rw [hbk]; exact u1) (wp_pure ?_)
      have hj32 : j < 2 ^ 32 := by
        have := addLvl_spec (atI a i (a.lvl z)) hr1.lv.ok
        rw [p1] at this
        have h1 : j < a3.nl := this.lt
        have := p3.nl.1; omega
      refine ⟨k + 1, xs ++ [j], a3, hk', ?_, ?_, hf1.trans hf3, p3.frame hD fun q c => u4 q (ne_of_toNat ?_), fun t x hx => ?_, by rw [List.length_append, hlen]; rfl, ?_, fun q q1 q2 q3 => ?_,
        fun q q1 q2 q3 => ?_⟩
      · rw [htk, addLvlL_append, hadd]
        dsimp only
        rw [addLvlL, p1]; rfl
      · show [nw k + 1, _, _, _, _, _, _] = _
        rw [nw_succ (by omega)]
      · have := (hAG q c).2; omega
      · by_cases ht : t < xs.length
        · rw [List.getElem?_append_left ht] at hx
          have := hbs t (by omega)
          show ld32 C n1 _ = _
          rw [u3 _ (by omega) (ne_of_toNat (by omega)), T32 _ (by omega) (by omega) (by omega)]; exact hbuf t x hx
        · rw [List.getElem?_append_right (by omega)] at hx
          have ht0 : t - xs.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1
            rw [List.length_singleton] at this; omega
          rw [ht0] at hx
          obtain rfl : j = x := Option.some.inj hx
          obtain rfl : t = k := by omega
          show ld32 C n1 _ = _
          rw [u2, lo32_small (by rw [nw_toNat hj32]; exact hj32)]
      · show n1 GSS = _
        rw [u4 _ (ne_of_toNat (by omega)), p4 _ fun c => (hAG _ (.inl c)).1 rfl]; exact hg1
      · show ld32 C n1 q = _
        rw [u3 q q2 (ne_of_toNat (by omega)), T32 q q2 (by omega) (by omega)]; exact hkp q q1 q2 q3
      · show n1 q = _
        rw [u4 q (fun e => q2 (by rw [e]; exact ⟨⟨by omega, by omega⟩, by omega⟩)), p4 q q1]; exact hfr q q1 q2 q3
    · show n0 q = _
      rw [hn0']; exact upd1_ne _ _ (hAG q c).1
    · show n0 GSS = _
      rw [hn0']; exact upd1_self _ _ _
    · refine ld32_congr q2 ?_
      show n0 _ = _
      have := align8_toNat q
      rw [hn0']; exact upd1_ne _ _ (ne_of_toNat (by omega))
    · show n0 q = _
      rw [hn0']; exact upd1_ne _ _ q3
  -- the list
  rintro vs s4 ⟨xs, a1, hadd, rfl, hf4, hr4, hbuf, hlen, hg4, hkp, hfr⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨x1, ok1, lt1, mp1⟩ := addLvlL_spec V hok
  rw [hadd] at x1 ok1 lt1 mp1
  have x1 : LExt a a1 := x1
  have lt1 : ∀ x ∈ xs, x < a1.nl := lt1
  have mp1 : xs.map a1.lvl = V := mp1
  obtain ⟨r1, P1, hP1, h26', R1, R2⟩ := hr4.ls
  have c41 := hr4.nl.1
  have hden : LsDen a1 V ⟨false, xs, P1⟩ := .inl ⟨rfl, lt1, mp1.symm⟩
  refine wp_call ((ll_mk_wp (s := s4.dec) (nmf := false) hD hX R1 h26' hr4.lv (hf.same hf4) hbuf (by omega) (by omega) (fun x hx => by have := lt1 x hx; omega)
    ⟨by omega, by omega⟩ hden (fun q => absurd q (by decide))).imp ?_ fun _ _ _ x => wp_throw x) |> fun t => by rw [hlen] at t; exact t
  rintro w s5 ⟨hf5, hfr5, hor⟩
  have hfr5 : ∀ q, ¬ LlOwn q → s5.mem q = s4.mem q := hfr5
  have nA : ∀ q, LlOwn q → ¬ AreaT q ∧ q ≠ GSS := fun q c => by
    have := hAG q (.inr (.inl c.ls))
    have h1 := this.2
    refine ⟨fun d => ?_, this.1⟩
    unfold AreaT at d; omega
  have nm4 : ∀ p ps, NmL C s.mem a p ps → NmL C s4.mem a1 p ps := fun p ps q =>
    q.frame h26 x1.ext fun q c => hfr q (fun d => d.elim (fun d => d.sep.1 c.ls) fun d => (LiT.sep d).1 c.ls) (fun z => (nA q c).1 z.1) (nA q c).2
  have hf5 : SameF s4.ffi s5.ffi := hf5
  obtain ⟨j, a2, hput, rfl, x2, hn2, hr5, nm5⟩ : ∃ j a2, putLvls a1 V = (j, a2) ∧ w = nw j ∧ a1.Ext a2 ∧ a2.nin = a1.nin ∧ Reps C s5.mem a2 ∧
      ∀ p ps, NmL C s.mem a p ps → NmL C s5.mem a2 p ps := by
    have lv5 : LvRep C s5.mem a1 := hr4.lv.frame hD fun q c => hfr5 q fun d => c.sep.1 d.ls
    have ml5 : MemL C s5.mem a1 := hr4.ml.frame hD (.refl _) fun q c => hfr5 q fun d => (LiT.sep c).1 d.ls
    have mls5 : MemLs C s5.mem a1 := hr4.mls.frame hD (.refl _) fun q c => hfr5 q fun d => LsT.sep c d.ls
    rcases hor with ⟨j, hj, hj1, hj2, rfl, L5⟩ | ⟨hno, rfl, r', P', hP', hr', h26'', L5⟩
    · have hjV : a1.lvls j = V := by
        rcases R1.den j hj with ⟨-, -, g⟩ | ⟨g, -⟩
        · rw [g, hj2]; exact mp1
        · rw [hj1] at g; exact absurd g (by decide)
      exact ⟨j, a1, putLvls_stored R1.inj hj hjV, rfl, .refl _, rfl, ⟨lv5,
        ⟨r1, P1, hP1, h26', L5, R2.move (.refl _) rfl (fun _ _ => rfl) hfr5⟩, ml5, mls5,
        hr4.mi.frame hD hr4.ls.nin rfl (Nat.le_refl _) fun q c => hfr5 q c.nll⟩, fun p ps q => (nm4 p ps q).move h26' R1 L5 (.refl _) fun _ _ => rfl⟩
    · have hx := pushLs_ext a1 V
      refine ⟨a1.nls, pushLs a1 V, putLvls_new ?_, rfl, hx, rfl, ⟨lv5.push V, ⟨r', P', hP', h26'', L5, R2.move hx rfl hr' hfr5⟩,
        ml5.frame hD hx fun _ _ => rfl, mls5.frame hD hx fun _ _ => rfl,
        hr4.mi.frame hD hr4.ls.nin rfl hx.nls fun q c => hfr5 q c.nll⟩, fun p ps q => (nm4 p ps q).move h26' R1 L5 hx hr'⟩
      rw [← mp1]; exact R1.fresh hr4.lv lt1 hno
  have sp := putLvls_spec a1 V
  rw [hput] at sp
  obtain ⟨-, hj2, hjV, -, -⟩ := sp
  have hj2 : j < a2.nls := hj2
  have hjV : a2.lvls j = V := hjV
  have x12 : a.Ext a2 := x1.ext.trans x2
  have hadL : addLs a l V = (j, a2) := by
    unfold addLs
    split
    · rename_i e
      have e' : V = (r l).l.map a.lvl := e.trans hx2
      rw [e', addLvlL_stored _ hok hx1] at hadd
      obtain ⟨-, rfl⟩ := Prod.mk.inj hadd
      rw [← hput]; exact (putLvls_stored L1.inj hl e.symm).symm
    · rw [hadd]; exact hput
  refine wp_st64 cS ?_
  obtain ⟨n6, hn6⟩ : ∃ n6, n6 = upd1 s5.mem GSS b := ⟨_, rfl⟩
  rw [show upd1 s5.mem 68719477760 b = n6 from hn6.symm]
  have hr6 : Reps C n6 a2 := hr5.frame hD fun q c => by rw [hn6]; exact upd1_ne _ _ (hAG q c).1
  obtain ⟨g, y1, y2⟩ := hr6.mls
  have hj32 : j + 1 < 2 ^ 32 := by
    obtain ⟨_, _, _, h, _⟩ := hr6.ls; omega
  refine wp_popS (wp_seqI (fun vs s' => ∃ rest, vs = nw j :: rest ∧ LsiPost C a l V b s (nw j) s') (wp_call ((T64.tab_put_wp (s := St.dec ⟨n6, s5.clock, s5.ffi⟩)
    hX (layLSI hD) y1 k0 ((hf.same hf4).same hf5)).imp ?_ fun _ _ _ x => wp_throw x)) ?_)
  · rintro _ s7 ⟨z1, z2, z3⟩
    have z3 : ∀ q, ¬ T64.Own nLSINST.d nLSINST.p 26 q → s7.mem q = n6 q := z3
    refine wp_pure ⟨_, rfl, (hf4.trans hf5).trans z1, j, a2, hadL, rfl, ⟨?_, ?_, ?_, ⟨_, z2, fun k hk => ?_⟩, hr6.mi.frame hD hr6.ls.nin rfl (Nat.le_refl _) fun q c => z3 q c.sep.2.2⟩, ?_, fun q q1 q2 q3 => ?_, fun q q1 q2 q3 => ?_, fun p ps q => ?_⟩
    · exact hr6.lv.frame hD fun q c => z3 q c.sep.2.2
    · exact hr6.ls.frame hD (.refl _) fun q c => z3 q fun d => LsT.sep d c
    · exact hr6.ml.frame hD (.refl _) fun q c => z3 q (LiT.sep c).2.2
    · unfold T64.fset at hk ⊢
      split at hk
      · rename_i e
        rw [ite_eq_left e]
        refine ⟨i, l, j, Nat.lt_of_lt_of_le hi x12.nin, Nat.lt_of_lt_of_le hl x12.nls, hj2, e, ?_, ?_, xs, fun x hx => Nat.lt_of_lt_of_le (lt1 x hx) x2.nl, ?_⟩
        · rw [nw_succ (by omega)]
          exact lo32_small (by rw [nw_toNat hj32]; exact hj32)
        · rw [hjV, x12.lvls l hl, hV]
          exact List.map_congr_left fun L _ => (atI_ext x12 hi L).symm
        · rw [hjV, ← mp1]
          exact List.map_congr_left fun x hx => (x2.lvl x (lt1 x hx)).symm
      · rename_i e
        rw [ite_eq_right e]; exact y2 k hk
    · rw [z3 _ fun c => (hAG _ (.inr (.inr (.inl c)))).1 rfl, hn6]; exact upd1_self _ _ _
    · have hq := align8_toNat q
      rw [ld32_congr q2 (z3 _ fun c => (hAG _ (.inr (.inr (.inl c)))).2 ⟨by omega, by omega⟩), hn6, ld32_congr q2 (upd1_ne _ _ (ne_of_toNat (by omega))),
        ld32_congr q2 (hfr5 _ fun c => (hAG _ (.inr (.inl c.ls))).2 ⟨by omega, by omega⟩)]
      exact hkp q q1 q2 q3
    · have q1' := q1
      simp only [LvA, not_or] at q1
      rw [z3 q q1.2.2.1, hn6, upd1_ne _ _ q3, hfr5 q fun c => q1.2.1 c.ls]; exact hfr q q1.1 q2 q3
    · refine (nm5 p ps q).frame ?_ (.refl _) fun q c => ?_
      · obtain ⟨_, _, _, h, _⟩ := hr5.ls; exact h
      · rw [z3 q fun d => LsT.sep d c.ls, hn6]; exact upd1_ne _ _ (nA q c).2
  · rintro vs s8 ⟨rest, rfl, hq⟩
    exact wp_pure hq

/-- The level store, with the lists of names `S`: they are what the table of constants refers to. -/
def RepsN (C : Ctx) (S : SPar) (m : W → W) (a : Atoms) : Prop := Reps C m a ∧ (∀ p ps, S p ps → NmL C m a p ps) ∧ Lit.LitRep C S.keep m a

/-- **The words of the atoms**: of the level store and of the literals. -/
def AtA (q : W) : Prop := LvA q ∨ Lit.LtA q

theorem AtA.lv {q : W} (h : LvA q) : AtA q := .inl h

theorem LvA.nlt {q : W} (h : LvA q) : ¬ Lit.LtA q := fun c => by
  have e9 : nINST.d.toNat = 68719480960 := rfl
  have h := h.num; have c := c.num; omega

theorem LtA.nss {q : W} (h : Lit.LtA q) : ¬ AreaT q ∧ q ≠ GSS := by
  have h := h.num
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : GSS.toNat = 68719477760 := rfl
  exact ⟨fun c => by unfold AreaT at c; omega, fun c => by subst c; omega⟩

theorem Reps.n26 {C : Ctx} {m : W → W} {a : Atoms} (h : Reps C m a) : a.nls < 2 ^ 26 := by
  obtain ⟨_, _, _, h, _⟩ := h.ls; exact h

/-- The names stay when the lists do not move. -/
theorem RepsN.next {C : Ctx} {S : SPar} {m m' : W → W} {a a' : Atoms} (h : RepsN C S m a) (h' : Reps C m' a') (hx : a.Ext a')
    (e : ∀ q, LlOwn q → m' q = m q) (hl : Lit.LitRep C S.keep m' a') : RepsN C S m' a' := ⟨h', fun p ps q => (h.2.1 p ps q).frame h.1.n26 hx e, hl⟩

theorem LiOwn.nll {q : W} (h : LlOwn q) : ¬ LiOwn q := fun d => d.elim (fun d => d.sep.1 h.ls) fun d => (LiT.sep d).1 h.ls

theorem addLs_lit (a : Atoms) (l : Nat) (V : List Level) (hk : LvOK a) : (addLs a l V).2.lit = a.lit ∧ (addLs a l V).2.litR = a.litR := by
  unfold addLs
  split
  · exact ⟨rfl, rfl⟩
  · obtain ⟨h1, -⟩ := addLvlL_spec V hk
    have q : ∀ (b : Atoms) L, (putLvls b L).2.lit = b.lit ∧ (putLvls b L).2.litR = b.litR := fun b L => by
      unfold putLvls; split <;> exact ⟨rfl, rfl⟩
    exact ⟨(q _ _).1.trans h1.lit, (q _ _).2.trans h1.litR⟩

/-- **The level services**: the program's `linst` and `lsinst` are those the evaluator asks for. -/
noncomputable def lvlSvc (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat)
    (S : SPar) : LvlSvc σ C (lvlOps slot) X where
  A := AtA
  Rep := RepsN C S
  sep := fun q h c => by
    have := h.imp LvA.num Lit.LtA.num
    have hs1 : SSBn = 143881404416 := rfl
    have hs2 : GSS.toNat = 68719477760 := rfl
    have hs3 : GEP.toNat = 68719477936 := rfl
    have eN : VN.toNat = 68719477768 := rfl
    have eS : SPP.toNat = 68719477776 := rfl
    have eF : FWP.toNat = 68719477784 := rfl
    rcases c with (c | c | c) | c | c | c | c | c | c | rfl | rfl
    · rcases c with c | rfl | rfl | c | c | c <;> omega
    · rcases c with c | rfl | c | c <;> omega
    · unfold AreaM at c; omega
    · unfold AreaC at c; omega
    · unfold AreaN at c; omega
    · unfold AreaFC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT at c; omega
    · omega
    · omega
  frame := fun _ _ _ e h => h.next (h.1.frame hD fun q c => e q (.inl c)) (.refl _) (fun q c => e q (.inl (.inr (.inl c.ls)))) (h.2.2.frame hD.reg rfl rfl fun q c => e q (.inr c))
  linst := fun s a l i b hS hl hi hf hb hg => by
    have h := hS.1
    rw [Fd_linst hctx]
    refine (linst_wp hctx hD hX (s.clock + 1) s a l i h hl hi hf (Nat.lt_succ_self _)).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, j, a', h2, rfl, h3, h4⟩
    have hT : ∀ q, AreaT q → ¬ LiOwn q := fun q hq c => by
      have := LvA.num (.inl c); have hs1 : SSBn = 143881404416 := rfl
      unfold AreaT at hq; omega
    have hG : ¬ LiOwn GSS := fun c => by
      have := LvA.num (.inl c); have hs2 : GSS.toNat = 68719477760 := rfl
      omega
    have sp := addLvl_spec (atI a i (a.lvl l)) h.lv.ok
    rw [h2] at sp
    have hlt : j < a'.nl := sp.lt
    have hn := h3.nl.1
    refine ⟨h1, j, a', ?_, rfl, by omega, hS.next h3 (show LExt a a' from sp.ext).ext (fun q c => h4 q (LiOwn.nll c)) (hS.2.2.frame hD.reg (show LExt a a' from sp.ext).lit (show LExt a a' from sp.ext).litR fun q c => h4 q fun d => LvA.nlt (.inl d) c), (h4 _ hG).trans hg, Keep.of_out ?_ fun q hq => h4 q (hT q hq), fun q q1 _ _ => h4 q fun c => q1 (.inl (.inl c))⟩
    · show (open Classical in if LvOK a then Except.ok (addLvl (atI a i (a.lvl l)) a) else Except.error NM.L2.Err.internal) = _
      rw [ite_eq_left h.lv.ok, h2]
    · have := hb.hi; have hs2 : SSE = 148176367616 := rfl
      omega
  lsinst := fun s a l i b hS hl hi hf hb hg => by
    have h := hS.1
    rw [Fd_lsinst hctx]
    refine (lsinst_wp hctx hD hX h hl hi hf hb hg).imp ?_ fun _ _ _ x => x
    rintro w s' ⟨h1, j, a', h2, rfl, h3, h4, h5, h6, h8⟩
    have h7 : (lvlOps slot).lsinst a l i = .ok (j, a') := by
      show (open Classical in if LvOK a then Except.ok (addLs a l ((a.lvls l).map (atI a i))) else Except.error NM.L2.Err.internal) = _
      rw [ite_eq_left h.lv.ok, h2]
    have hlt := ((lvlOps_ok slot).lsinst a a' l i j hl hi h7).2.1
    obtain ⟨_, _, _, hn, _⟩ := h3.ls
    have hlt' := addLs_lit a l ((a.lvls l).map (atI a i)) h.lv.ok
    rw [h2] at hlt'
    exact ⟨h1, j, a', h7, rfl, by omega, ⟨h3, fun p ps q => h8 p ps (hS.2.1 p ps q), hS.2.2.frame hD.reg hlt'.1 hlt'.2 fun q c =>
      h6 q (fun d => LvA.nlt d c) (fun z => (LtA.nss c).1 z.1) (LtA.nss c).2⟩, h4, h5, fun q q1 q2 => h6 q (fun d => q1 (.inl d)) fun z => q2 z.1⟩

end

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.lsinst_wp
#print axioms ConPanqueque.Lift.Lvl.lvlSvc
