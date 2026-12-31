import ConPanqueque.T.Ex.SpineWalk
import ConPanqueque.T.Blk
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# The spine, by two loops

`spineP C pf ph rest`: the application spine of the handle in `ph`, with the fuel in `pf`, as one fresh block
of `2n + 5` words: the record `[head, args, nodes]`, then the argument block (`n`, then the arguments innermost
first), then the node block. The first loop walks the function positions down to the head, counting the `n`
nodes (with `getAppSpineGo`'s fuel test at every node and at the head); the second walks them again from the
top, storing each node and its argument at position `i = n, n - 1, …, 1`. Both views are `eViewAW`, the
wide-app decode. `spine_spec` hands `rest` the record (`sR`), the argument block (`sT`) and the twin's answer
(`getAppSpineGo`, via a `Walk`).
-/

namespace ConPanqueque.T.SW
open ConPanqueque.T ConPanqueque.T.Ex

def sN := ofString "swn"
def sR := ofString "swr"
def sT := ofString "swt"
def sU := ofString "swu"
def sA := ofString "swa"
def sB := ofString "swb"

def spLocals : List MlS := [lDh, lGk, lDt, lDi, lDc, lDn, lRp, sN, sR, sT, sU, sA, sB]

abbrev DS : List MlS := ctxLocals ++ spLocals

def countLoop : ProgHOL 64 :=
  .while (wideE lDh) (.seq (.ite (eqZW lGk) hang .skip) (.seq eViewAW
    (.seq (.assign .local lDh (.load .one (vv lRp))) (.seq (.assign .local lGk (.op .sub [vv lGk, .const 1]))
      (.assign .local sN (.op .add [vv sN, .const 1]))))))

def fillLoop : ProgHOL 64 :=
  .while (vv lGk) (.seq eViewAW (.seq (.assign .local sA (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.assign .local sB (.load .one (vv lRp)))
    (.seq (.store (.op .add [vv sT, .shift .lsl (vv lGk) (.const 3)]) (vv sA))
    (.seq (.store (.op .add [vv sU, .shift .lsl (vv lGk) (.const 3)]) (vv lDh))
    (.seq (.assign .local lDh (vv sB)) (.assign .local lGk (.op .sub [vv lGk, .const 1]))))))))

def spineP (C : Ctx) (pf ph : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local lDh (vv ph)) (.seq (.assign .local lGk (vv pf)) (.seq (.assign .local sN (.const 0))
  (.seq countLoop
  (.seq (.ite (eqZW lGk) hang .skip) (.seq (.ite (narrowAppE lDh) hang .skip)
  (.seq (.ite (.shift .lsr (vv sN) (.const 40)) hang .skip)
  (allocP C sR (.shift .lsl (.op .add [.op .add [vv sN, vv sN], .const 5]) (.const 3))
  (.seq (.store (vv sR) (vv lDh))
  (.seq (.assign .local sT (.op .add [vv sR, .const 24]))
  (.seq (.assign .local sU (.op .add [.op .add [vv sR, .const 32], .shift .lsl (vv sN) (.const 3)]))
  (.seq (.store (.op .add [vv sR, .const 8]) (vv sT))
  (.seq (.store (.op .add [vv sR, .const 16]) (vv sU))
  (.seq (.store (vv sT) (vv sN))
  (.seq (.store (vv sU) (vv sN))
  (.seq (.assign .local lDh (vv ph)) (.seq (.assign .local lGk (vv sN))
  (.seq fillLoop rest)))))))))))))))))

section
variable {σ : Type}

theorem sev_wideE (Γ : Env) (h : EIdx) (hx : Γ.get lDh = some (Enc.idxW h)) :
    sev Γ (wideE lDh) = some (bw (h.isWide = true)) := by
  simp only [wideE, sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    show (30 : BitVec 64).toNat < 64 from by decide, ↓reduceIte, Option.map_some]
  rw [idxW_wide]

theorem sev_narrowAppE (Γ : Env) (h : EIdx) (hx : Γ.get lDh = some (Enc.idxW h)) :
    sev Γ (narrowAppE lDh) = some (bw ((Enc.idxW h >>> (26 : Nat)) &&& 31 = 4)) := by
  simp only [narrowAppE, sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    show (26 : BitVec 64).toNat < 64 from by decide, ↓reduceIte, Option.map_some]
  by_cases e : (Enc.idxW h >>> (26 : Nat)) &&& 31 = 4
  · simp [bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · simp [bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]

theorem bw_wide {h : EIdx} (hw : bw (h.isWide = true) ≠ 0) : h.isWide = true := by
  cases c : h.isWide
  · simp [bw, c] at hw
  · rfl

theorem bw_narrow {h : EIdx} (hw : bw (h.isWide = true) = 0) : h.isWide = false := by
  cases c : h.isWide
  · rfl
  · simp [bw, c] at hw

theorem sw_addr (C : Ctx) (a i : Nat) (h : 8 * (a + i) < 2 ^ 64) :
    cellA C a + BitVec.ofNat 64 i <<< (3 : BitVec 64).toNat = cellA C (a + i) := by
  have e : BitVec.ofNat 64 i <<< (3 : BitVec 64).toNat = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    show i * 2 ^ 3 % 2 ^ 64 = 8 * i % 2 ^ 64
    omega
  rw [e]; simp only [cellA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem sw_off (C : Ctx) (a k : Nat) : cellA C a + BitVec.ofNat 64 (8 * k) = cellA C (a + k) := by
  simp only [cellA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem sw_size (k : Nat) (hk : k < 2 ^ 40) :
    (BitVec.ofNat 64 k + BitVec.ofNat 64 k + 5) <<< (3 : BitVec 64).toNat = BitVec.ofNat 64 (8 * (2 * k + 5)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show ((k % 2 ^ 64 + k % 2 ^ 64) % 2 ^ 64 + 5 % 2 ^ 64) % 2 ^ 64 * 2 ^ 3 % 2 ^ 64 = 8 * (2 * k + 5) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k + k < 2 ^ 64 by omega)]
  omega

theorem sw_succ (k : Nat) : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

theorem sw_lt40 (k : Nat) (hk : k < 2 ^ 64) (h : BitVec.ofNat 64 k >>> (40 : BitVec 64).toNat = 0) : k < 2 ^ 40 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk] at this
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [h0] at this
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this

theorem sw_ofNat_eq0 (k : Nat) (hk : k < 2 ^ 64) (h : BitVec.ofNat 64 k = 0) : k = 0 := by
  have := congrArg BitVec.toNat h; simp at this; omega

/-- The frame: every name outside `spLocals` keeps its value. -/
def Fr (Γ' Γ : Env) : Prop := ∀ y, y ∉ spLocals → Γ'.get y = Γ.get y

theorem fr_cons {Γ' Γ : Env} (x : MlS) (v : BitVec 64) (hx : x ∈ spLocals) (h : Fr Γ' Γ) : Fr ((x, v) :: Γ') Γ :=
  fun y hy => by
    rw [Env.get_cons, ite_eq_right (by intro e; subst e; exact hy hx)]; exact h y hy

theorem fr_kill {Γ' Γ : Env} (h : Fr Γ' Γ) : Fr (Γ'.kill awOut) Γ :=
  fun y hy => by
    rw [Env.get_kill_of _ _ _ (fun hm => hy (by
      simp only [awOut, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide))]
    exact h y hy

/-- The counting loop's points: `k` nodes walked, down to `h'`. -/
def LC (C : Ctx) (s : AState) {α : Type} (m : AM α) (h : EIdx) (fuel : Nat) (Γ : Env) (pt : LoopPt α) : Prop :=
  C = pt.C ∧ s = pt.s ∧ m = pt.m ∧ ∃ k h' ps, Walk s.store h ps h' ∧ ps.length = k ∧ k ≤ fuel ∧
    pt.Γ.get lDh = some (Enc.idxW h') ∧ pt.Γ.get lGk = some (BitVec.ofNat 64 (fuel - k)) ∧
    pt.Γ.get sN = some (BitVec.ofNat 64 k) ∧ Fr pt.Γ Γ

/-- The counting loop. -/
theorem count_spec {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (s : AState) (Γ Γ1 : Env) (fuel : Nat) (h : EIdx) (hf : fuel < 2 ^ 64)
    (gfl : Γ.get lFle = some C.FLe) (gdir : Γ.get lDir = some C.L.DIR)
    (g1h : Γ1.get lDh = some (Enc.idxW h)) (g1k : Γ1.get lGk = some (BitVec.ofNat 64 fuel))
    (g1n : Γ1.get sN = some (BitVec.ofNat 64 0)) (g1f : Fr Γ1 Γ)
    (hk : ∀ k h' ps Γ', Walk s.store h ps h' → ps.length = k → k ≤ fuel → h'.isWide = false →
      Γ'.get lDh = some (Enc.idxW h') → Γ'.get lGk = some (BitVec.ofNat 64 (fuel - k)) →
      Γ'.get sN = some (BitVec.ofNat 64 k) → Fr Γ' Γ →
      SpecR (Inv C s Γ' [] DS) rest s m R) :
    SpecR (Inv C s Γ1 [] DS) (.seq countLoop rest) s m R := by
  have hp0 : LC C s m h fuel Γ ⟨C, s, Γ1, m⟩ :=
    ⟨rfl, rfl, rfl, 0, h, [], rfl, rfl, Nat.zero_le _, g1h, by simpa using g1k, g1n, g1f⟩
  refine (specR_whileT (σ := σ) (D := DS) (LC C s m h fuel Γ) ⟨C, s, Γ1, m⟩ hp0 ?_ : _)
  rintro ⟨pC, ps0, pΓ, pm⟩ ⟨hC, hs, hm, k, h', ps, hwk, hlen, hkf, gdh, ggk, gsn, gfr⟩ _
  simp only at hC hs hm gdh ggk gsn gfr ⊢
  subst hC hs hm
  refine ⟨_, sev_wideE pΓ h' gdh, fun hw0 => hk k h' ps pΓ hwk hlen hkf (bw_narrow hw0) gdh ggk gsn gfr,
    fun hw1 => ?_⟩
  have hw := bw_wide hw1
  refine step_seq (step_nz lGk (fuel - k) (by omega) ggk) (step_pure fun hk0 => ?_)
  have gfl' : pΓ.get lFle = some C.FLe := by rw [gfr lFle (by decide)]; exact gfl
  have gdir' : pΓ.get lDir = some C.L.DIR := by rw [gfr lDir (by decide)]; exact gdir
  refine step_seq (step_viewAW h' hw gdh gfl' gdir' (by decide)) ?_
  rintro t ⟨f, a, P, hv, ht⟩
  let Γv : Env := (lRp, P) :: pΓ.kill awOut
  have gk : ∀ y, y ∉ awOut → y ≠ lRp → Γv.get y = pΓ.get y := by
    intro y h1 h2; simp only [Γv, Env.get, ite_eq_right h2]; exact Env.get_kill_of _ _ _ h1
  let Γa : Env := (lDh, Enc.idxW f) :: Γv
  let Γb : Env := (lGk, BitVec.ofNat 64 (fuel - (k + 1))) :: Γa
  have s1 := step_loadI (C := C) (s := s) (Γ := Γv) (M := (P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: [])
    (D := DS) (σ := σ) lDh (vv lRp) P (Enc.idxW f) (by decide) (by simp [sev, vv, Γv, Env.get]) (by simp)
  have s2 := step_assignI (C := C) (s := s) (Γ := Γa) (M := (P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: [])
    (D := DS) (σ := σ) lGk (.op .sub [vv lGk, .const 1]) (BitVec.ofNat 64 (fuel - (k + 1))) (by decide) (by
      simp only [sev, vv, Γa, Env.get, show lGk ≠ lDh from by decide, ↓reduceIte, Option.bind_eq_bind,
        Option.pure_def]
      rw [gk _ (by decide) (by decide), ggk]; simp only [Option.bind_some, Option.some.injEq]
      rw [show fuel - k = (fuel - (k + 1)) + 1 by omega]
      exact ofNat_succ_sub_one _)
  have s3 := step_assignI (C := C) (s := s) (Γ := Γb) (M := (P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: [])
    (D := DS) (σ := σ) sN (.op .add [vv sN, .const 1]) (BitVec.ofNat 64 (k + 1)) (by decide) (by
      simp only [sev, vv, Γb, Γa, Env.get, show sN ≠ lDh from by decide, show sN ≠ lGk from by decide, ↓reduceIte,
        Option.bind_eq_bind, Option.pure_def]
      rw [gk _ (by decide) (by decide), gsn]; simp only [Option.bind_some, Option.some.injEq]
      exact sw_succ k)
  rcases (step_seq s1 (step_seq s2 s3)) t ht with hst | ⟨hn, hq⟩
  · exact Or.inl hst
  refine Or.inr ⟨hn, ⟨C, s, (sN, BitVec.ofNat 64 (k + 1)) :: Γb, m⟩,
    ⟨rfl, rfl, rfl, k + 1, f, ps ++ [(h', a)], walk_snoc hwk hw hv, by simp [hlen], by omega,
      ?_, ?_, by simp [Env.get], ?_⟩, rfl, inv_dropMemW hq⟩
  · simp [Γb, Γa, Env.get, show lDh ≠ sN from by decide, show lDh ≠ lGk from by decide]
  · simp [Γb, Env.get, show lGk ≠ sN from by decide]
  · exact fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fr_cons _ _ (by decide)
      (fr_cons _ _ (by decide) (fr_kill gfr))))


theorem sev_idx (C : Ctx) (Γ : Env) (b x : MlS) (a i : Nat) (hb : Γ.get b = some (cellA C a))
    (hx : Γ.get x = some (BitVec.ofNat 64 i)) (h : 8 * (a + i) < 2 ^ 64) :
    sev Γ (.op .add [vv b, .shift .lsl (vv x) (.const 3)]) = some (cellA C (a + i)) := by
  simp only [sev, vv, hb, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    show (3 : BitVec 64).toNat < 64 from by decide, ↓reduceIte, Option.map_some]
  rw [sw_addr C a i h]

theorem sw_prefix_set {l L : List (BitVec 64)} (h : l <+: L) (c : Nat) (hc : l.length ≤ c) (w : BitVec 64) :
    l <+: L.set c w := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.set (c - l.length) w, by rw [List.set_append_right _ _ hc]⟩

/-- The filling loop's points: `j` nodes stored, the walk going on from `h''`. -/
def LF (C : Ctx) (s : AState) {α : Type} (m : AM α) (Γ : Env) (k o : Nat) (ps : List (EIdx × EIdx)) (h' : EIdx)
    (H1 : List (BitVec 64)) (pt : LoopPt α) : Prop :=
  s = pt.s ∧ m = pt.m ∧ ∃ j G h'', pt.C = ctxH C G ∧ j ≤ k ∧ H1 <+: G ∧ G.length = o + (2 * k + 5) ∧
    G[o]? = some (Enc.idxW h') ∧ G[o + 1]? = some (cellA C (o + 3)) ∧ G[o + 2]? = some (cellA C (o + 4 + k)) ∧
    G[o + 3]? = some (BitVec.ofNat 64 k) ∧ G[o + 4 + k]? = some (BitVec.ofNat 64 k) ∧
    (∀ e, k - j ≤ e → e < k → ∃ p, ps[k - 1 - e]? = some p ∧ G[o + 4 + e]? = some (Enc.idxW p.2) ∧
      G[o + 5 + k + e]? = some (Enc.idxW p.1)) ∧
    Walk s.store h'' (ps.drop j) h' ∧ pt.Γ.get lDh = some (Enc.idxW h'') ∧
    pt.Γ.get lGk = some (BitVec.ofNat 64 (k - j)) ∧ pt.Γ.get sT = some (cellA C (o + 3)) ∧
    pt.Γ.get sU = some (cellA C (o + 4 + k)) ∧ pt.Γ.get sR = some (cellA C o) ∧ Fr pt.Γ Γ

theorem fill_specS {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ Γ2 : Env) (k o : Nat) (ps : List (EIdx × EIdx)) (h h' : EIdx)
    (H1 G0 : List (BitVec 64))
    (gfl : Γ.get lFle = some C.FLe) (gdir : Γ.get lDir = some C.L.DIR)
    (hwk : Walk s.store h ps h') (hlen : ps.length = k) (ho : o = H1.length) (hp : H1 <+: G0)
    (hG : G0.length = o + (2 * k + 5)) (hfit : 8 * (o + (2 * k + 5)) < 2 ^ 64)
    (c0 : G0[o]? = some (Enc.idxW h')) (c1 : G0[o + 1]? = some (cellA C (o + 3)))
    (c2 : G0[o + 2]? = some (cellA C (o + 4 + k)))
    (c3 : G0[o + 3]? = some (BitVec.ofNat 64 k)) (c4 : G0[o + 4 + k]? = some (BitVec.ofNat 64 k))
    (g2h : Γ2.get lDh = some (Enc.idxW h)) (g2k : Γ2.get lGk = some (BitVec.ofNat 64 k))
    (g2t : Γ2.get sT = some (cellA C (o + 3))) (g2u : Γ2.get sU = some (cellA C (o + 4 + k)))
    (g2r : Γ2.get sR = some (cellA C o)) (g2f : Fr Γ2 Γ)
    (hk : ∀ (G : List (BitVec 64)) (Γ' : Env), H1 <+: G → G[o]? = some (Enc.idxW h') →
      G[o + 1]? = some (cellA C (o + 3)) → G[o + 2]? = some (cellA C (o + 4 + k)) →
      BlkAt G (o + 3) (((ps.map Prod.snd).reverse.toArray).toList.map Enc.idxW) →
      BlkAt G (o + 4 + k) (((ps.map Prod.fst).reverse.toArray).toList.map Enc.idxW) →
      Γ'.get sR = some (cellA C o) → Γ'.get sT = some (cellA C (o + 3)) → Fr Γ' Γ →
      SpecR (Inv (ctxH C G) s Γ' [] DS) rest s m R) :
    SpecR (Inv (ctxH C G0) s Γ2 [] DS) (.seq fillLoop rest) s m R := by
  have hp0 : LF C s m Γ k o ps h' H1 ⟨ctxH C G0, s, Γ2, m⟩ :=
    ⟨rfl, rfl, 0, G0, h, rfl, Nat.zero_le _, hp, hG, c0, c1, c2, c3, c4, fun e h1 h2 => absurd h2 (by omega),
      by simpa using hwk, g2h, by simpa using g2k, g2t, g2u, g2r, g2f⟩
  refine (specR_whileT (σ := σ) (D := DS) (LF C s m Γ k o ps h' H1) ⟨ctxH C G0, s, Γ2, m⟩ hp0 ?_ : _)
  rintro ⟨pC, ps0, pΓ, pm⟩ ⟨hs, hm, j, G, h'', hpC, hjk, hpG, hGl, d0, d1, d2, d3, d4, hdone, hwk', gdh, ggk, gst, gsu,
    gsr, gfr⟩ _
  simp only at hs hm hpC gdh ggk gst gsu gsr gfr ⊢
  subst hs hm hpC
  have hk64 : k < 2 ^ 64 := by omega
  refine ⟨BitVec.ofNat 64 (k - j), by simp [sev, vv, ggk], fun hw0 => ?_, fun hw1 => ?_⟩
  · -- done: all `k` nodes stored
    have hj : j = k := by have := sw_ofNat_eq0 (k - j) (by omega) hw0; omega
    subst hj
    refine hk G pΓ hpG d0 d1 d2 ⟨?_, fun i hi => ?_⟩ ⟨?_, fun i hi => ?_⟩ gsr gst gfr
    · simpa [hlen] using d3
    · simp only [List.length_map, List.length_reverse, hlen] at hi
      obtain ⟨p, hp1, hp2, _⟩ := hdone i (by omega) hi
      rw [show o + 3 + 1 + i = o + 4 + i by omega, hp2]
      have hlt : j - 1 - i < ps.length := by omega
      rw [List.getElem?_eq_some_iff] at hp1
      obtain ⟨_, hp1⟩ := hp1
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, hlen, ← hp1]
    · simpa [hlen] using d4
    · simp only [List.length_map, List.length_reverse, hlen] at hi
      obtain ⟨p, hp1, _, hp3⟩ := hdone i (by omega) hi
      rw [show o + 4 + j + 1 + i = o + 5 + j + i by omega, hp3]
      rw [List.getElem?_eq_some_iff] at hp1
      obtain ⟨_, hp1⟩ := hp1
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, hlen, ← hp1]
  · -- one more node
    have hjk' : j < k := by
      refine Nat.lt_of_le_of_ne hjk fun e => hw1 ?_
      subst e; simp
    rw [List.drop_eq_getElem_cons (by omega : j < ps.length)] at hwk'
    obtain ⟨e1, hw, f, hv, hwk''⟩ := walk_cons hwk'
    have gfl' : pΓ.get lFle = some (ctxH C G).FLe := by rw [gfr lFle (by decide)]; exact gfl
    have gdir' : pΓ.get lDir = some (ctxH C G).L.DIR := by rw [gfr lDir (by decide)]; exact gdir
    refine step_seq (step_viewAW (C := ctxH C G) h'' hw gdh gfl' gdir' (by decide)) ?_
    rintro t ⟨f2, a2, P, hv2, ht⟩
    rw [hv] at hv2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv2)
    let Γv : Env := (lRp, P) :: pΓ.kill awOut
    let Γa : Env := (sA, Enc.idxW ps[j].2) :: Γv
    let Γb : Env := (sB, Enc.idxW f) :: Γa
    have gb : ∀ y, y ∉ awOut → y ≠ lRp → y ≠ sA → y ≠ sB → Γb.get y = pΓ.get y := by
      intro y h1 h2 h3 h4
      simp only [Γb, Γa, Γv, Env.get_cons, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; exact Env.get_kill_of _ _ _ h1
    let i := k - j
    let G1 := G.set (o + 3 + i) (Enc.idxW ps[j].2)
    let G2 := G1.set (o + 4 + k + i) (Enc.idxW h'')
    have hG1 : G1.length = o + (2 * k + 5) := by simp [G1, hGl]
    let Γd : Env := (lDh, Enc.idxW f) :: Γb
    let Γe : Env := (lGk, BitVec.ofNat 64 (k - (j + 1))) :: Γd
    let M2 : Mem := (P, Enc.idxW f) :: (P + 8, Enc.idxW ps[j].2) :: []
    have s1 := step_loadI (C := ctxH C G) (s := s) (Γ := Γv) (M := M2) (D := DS) (σ := σ) sA
      (.op .add [vv lRp, .const 8]) (P + 8) (Enc.idxW ps[j].2) (by decide) (by simp [sev, vv, Γv, Env.get]) (by simp [M2])
    have s2 := step_loadI (C := ctxH C G) (s := s) (Γ := Γa) (M := M2) (D := DS) (σ := σ) sB
      (vv lRp) P (Enc.idxW f) (by decide) (by simp [sev, vv, Γa, Γv, Env.get, show lRp ≠ sA from by decide])
      (by simp [M2])
    have s3 := step_heapStoreI (C := ctxH C G) (s := s) (Γ := Γb) (M := M2) (D := DS) (σ := σ) (ctxOK_H hok G)
      (.op .add [vv sT, .shift .lsl (vv lGk) (.const 3)]) (vv sA) (o + 3 + i) (by show _ < G.length; omega)
      (Enc.idxW ps[j].2)
      (sev_idx (ctxH C G) Γb sT lGk (o + 3) i (by rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact gst)
        (by rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact ggk) (by omega))
      (by simp [sev, vv, Γb, Γa, Env.get, show sA ≠ sB from by decide])
    have s4 := step_heapStoreI (C := ctxH C G1) (s := s) (Γ := Γb) (M := []) (D := DS) (σ := σ) (ctxOK_H hok G1)
      (.op .add [vv sU, .shift .lsl (vv lGk) (.const 3)]) (vv lDh) (o + 4 + k + i) (by show _ < G1.length; omega)
      (Enc.idxW h'')
      (sev_idx (ctxH C G1) Γb sU lGk (o + 4 + k) i
        (by rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact gsu)
        (by rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact ggk) (by omega))
      (by simp only [sev, vv]; rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact gdh)
    have s5 := step_assignI (C := ctxH C G2) (s := s) (Γ := Γb) (M := []) (D := DS) (σ := σ) lDh (vv sB)
      (Enc.idxW f) (by decide) (by simp [sev, vv, Γb, Env.get])
    have s6 := step_assignI (C := ctxH C G2) (s := s) (Γ := Γd) (M := []) (D := DS) (σ := σ) lGk
      (.op .sub [vv lGk, .const 1]) (BitVec.ofNat 64 (k - (j + 1))) (by decide) (by
        simp only [sev, vv, Γd, Env.get_cons, show lGk ≠ lDh from by decide, ↓reduceIte, Option.bind_eq_bind,
          Option.pure_def]
        rw [gb _ (by decide) (by decide) (by decide) (by decide), ggk]
        simp only [Option.bind_some, Option.some.injEq]
        rw [show k - j = (k - (j + 1)) + 1 by omega]
        exact ofNat_succ_sub_one _)
    rcases (step_seq s1 (step_seq s2 (step_seq s3 (step_seq s4 (step_seq s5 s6))))) t ht with hst | ⟨hn, hq⟩
    · exact Or.inl hst
    have hpre1 : H1 <+: G2 := sw_prefix_set (sw_prefix_set hpG _ (by omega) _) _ (by omega) _
    have g2 : ∀ c, c ≠ o + 3 + i → c ≠ o + 4 + k + i → G2[c]? = G[c]? := by
      intro c a1 a2
      simp only [G2, G1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    refine Or.inr ⟨hn, ⟨ctxH C G2, s, Γe, m⟩, ⟨rfl, rfl, j + 1, G2, f, rfl, by omega, hpre1, by simp [G2, hG1],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hq⟩
    · rw [g2 _ (by omega) (by omega)]; exact d0
    · rw [g2 _ (by omega) (by omega)]; exact d1
    · rw [g2 _ (by omega) (by omega)]; exact d2
    · rw [g2 _ (by omega) (by omega)]; exact d3
    · rw [g2 _ (by omega) (by omega)]; exact d4
    · intro e a1 a2
      by_cases enew : e = k - (j + 1)
      · subst enew
        refine ⟨ps[j], by rw [show k - 1 - (k - (j + 1)) = j by omega]; simp, ?_, ?_⟩
        · simp only [G2, G1]
          rw [List.getElem?_set_ne (by omega), show o + 4 + (k - (j + 1)) = o + 3 + i by omega,
            List.getElem?_set_self (by omega)]
        · simp only [G2, G1]
          rw [show o + 5 + k + (k - (j + 1)) = o + 4 + k + i by omega, List.getElem?_set_self (by simp; omega), e1]
      · obtain ⟨p, q1, q2, q3⟩ := hdone e (by omega) a2
        exact ⟨p, q1, by rw [g2 _ (by omega) (by omega)]; exact q2, by rw [g2 _ (by omega) (by omega)]; exact q3⟩
    · exact hwk''
    · simp [Γe, Γd, Env.get, show lDh ≠ lGk from by decide]
    · simp [Γe, Env.get]
    · simp only [Γe, Γd, Env.get_cons, show sT ≠ lGk from by decide, show sT ≠ lDh from by decide, ↓reduceIte]
      rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact gst
    · simp only [Γe, Γd, Env.get_cons, show sU ≠ lGk from by decide, show sU ≠ lDh from by decide, ↓reduceIte]
      rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact gsu
    · simp only [Γe, Γd, Env.get_cons, show sR ≠ lGk from by decide, show sR ≠ lDh from by decide, ↓reduceIte]
      rw [gb _ (by decide) (by decide) (by decide) (by decide)]; exact gsr
    · exact fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fr_cons _ _ (by decide)
        (fr_cons _ _ (by decide) (fr_kill gfr)))))


/-- **The spine**: `rest` gets the record `[head, args, nodes]` in `sR`, the argument block in `sT`, and the
twin's `getAppSpineGo` answer. -/
theorem spine_spec {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env)
    (pf ph : MlS) (fuel : Nat) (h : EIdx) (hf : fuel < 2 ^ 64) (hpf : pf ∉ spLocals) (hph : ph ∉ spLocals)
    (gf : Γ.get pf = some (BitVec.ofNat 64 fuel)) (gh : Γ.get ph = some (Enc.idxW h))
    (gfl : Γ.get lFle = some C.FLe) (gdir : Γ.get lDir = some C.L.DIR)
    (hk : ∀ (r : EIdx × Array EIdx × Array EIdx) (H' : List (BitVec 64)) (o pn : Nat) (Γ' : Env),
      getAppSpineGo fuel h s = .ok (r, s) → C.H <+: H' →
      Γ'.get sR = some (cellA C o) → Γ'.get sT = some (cellA C (o + 3)) →
      H'[o]? = some (Enc.idxW r.1) → H'[o + 1]? = some (cellA C (o + 3)) → H'[o + 2]? = some (cellA C pn) →
      BlkAt H' (o + 3) (r.2.1.toList.map Enc.idxW) → BlkAt H' pn (r.2.2.toList.map Enc.idxW) →
      SpecR (Inv (ctxH C H') s Γ' [] DS) rest s m R) :
    SpecR (Inv C s Γ [] DS) (spineP C pf ph rest) s m R := by
  have hpfs : ∀ y, y ∈ spLocals → pf ≠ y := fun y hy e => hpf (e ▸ hy)
  have hphs : ∀ y, y ∈ spLocals → ph ≠ y := fun y hy e => hph (e ▸ hy)
  unfold spineP
  refine specR_assignI lDh (vv ph) (Enc.idxW h) (by decide) (by simp only [sev, vv]; exact gh) ?_
  refine specR_assignI lGk (vv pf) (BitVec.ofNat 64 fuel) (by decide)
    (by simp only [sev, vv]; rw [Env.get_cons, ite_eq_right (hpfs lDh (by decide))]; exact gf) ?_
  refine specR_assignI sN (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine count_spec C s Γ _ fuel h hf gfl gdir (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])
    (by simp +decide [Env.get_cons])
    (fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fun _ _ => rfl))))
    (fun k h' ps Γ1 hwk hlen hkf hnw g1h g1k g1n g1f => ?_)
  refine specR_step (step_nz lGk (fuel - k) (by omega) g1k) (specR_pure fun hk0 => ?_)
  refine specR_step (step_ifW _ _ (sev_narrowAppE Γ1 h' g1h) (fun _ => step_hangW) (fun hz => step_mono' step_skipW
    (fun t ht => (⟨ht, hz⟩ : Inv C s Γ1 [] DS t ∧ _)))) (specR_pure fun hz => ?_)
  have hn4 : ¬ ((Enc.idxW h' >>> (26 : Nat)) &&& 31 = 4) := by
    intro e; unfold bw at hz; rw [ite_eq_left e] at hz; exact absurd hz (by decide)
  have ht4 : h'.tag ≠ 4 := fun e => hn4 ((narrow_app_iff h').mpr ⟨hnw, e⟩)
  have hrun := getAppSpineGo_walk s ps fuel h h' hwk ht4 (by omega)
  refine specR_step (step_ifW _ (BitVec.ofNat 64 k >>> (40 : BitVec 64).toNat)
    (by simp [sev, vv, g1n]) (fun _ => step_hangW) (fun hz => step_mono' step_skipW
    (fun t ht => (⟨ht, hz⟩ : Inv C s Γ1 [] DS t ∧ _)))) (specR_pure fun h40 => ?_)
  have hk40 := sw_lt40 k (by omega) h40
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  refine specR_allocI sR (.shift .lsl (.op .add [.op .add [vv sN, vv sN], .const 5]) (.const 3)) (2 * k + 5)
    (by omega) (by decide) (fun v => by
      simp only [sev, vv, Env.get_cons, show sN ≠ sR from by decide, ↓reduceIte, g1n, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, show (3 : BitVec 64).toNat < 64 from by decide, Option.map_some]
      rw [sw_size k hk40]) (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : C.H <+: H1 := hp1
  have hroom' : H1.length + (2 * k + 5) ≤ C.HN := hroom
  generalize ho : H1.length = o at hroom'
  have hfit : 8 * (o + (2 * k + 5)) < 2 ^ 64 := by omega
  let Γr : Env := (sR, cellA C o) :: Γ1
  have gr : ∀ y, y ≠ sR → Γr.get y = Γ1.get y := fun y hy => by simp only [Γr, Env.get_cons, ite_eq_right hy]
  let B0 := H1 ++ ws
  have hB0 : B0.length = o + (2 * k + 5) := by simp [B0, hws, ho]
  refine specR_heapStoreI (ctxOK_H hok _) (vv sR) (vv lDh) o (by show o < B0.length; omega) (Enc.idxW h')
    (by simp [sev, vv, Env.get]; rfl) (by simp only [sev, vv]; rw [gr _ (by decide)]; exact g1h) ?_
  let B1 := B0.set o (Enc.idxW h')
  refine specR_assignI sT (.op .add [vv sR, .const 24]) (cellA C (o + 3)) (by decide)
    (by simp [sev, vv, Env.get]; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl]; exact sw_off C o 3) ?_
  refine specR_assignI sU (.op .add [.op .add [vv sR, .const 32], .shift .lsl (vv sN) (.const 3)]) (cellA C (o + 4 + k))
    (by decide) (by
      simp only [sev, vv, Env.get_cons, show sR ≠ sT from by decide, show sN ≠ sT from by decide,
        show sN ≠ sR from by decide, ↓reduceIte, g1n, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        show (3 : BitVec 64).toNat < 64 from by decide, Option.map_some]
      rw [show (32 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl, sw_off C o 4, sw_addr C (o + 4) k (by omega)]) ?_
  let Γu : Env := (sU, cellA C (o + 4 + k)) :: (sT, cellA C (o + 3)) :: Γr
  have gu : ∀ y, y ≠ sU → y ≠ sT → y ≠ sR → Γu.get y = Γ1.get y := fun y h1 h2 h3 => by
    simp only [Γu, Γr, Env.get_cons, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have guR : Env.get ((sU, cellA C (o + 4 + k)) :: (sT, cellA C (o + 3)) :: (sR, cellA C o) :: Γ1) sR =
      some (cellA C o) := by simp +decide [Env.get]
  have guT : Env.get ((sU, cellA C (o + 4 + k)) :: (sT, cellA C (o + 3)) :: (sR, cellA C o) :: Γ1) sT =
      some (cellA C (o + 3)) := by simp +decide [Env.get]
  have guU : Env.get ((sU, cellA C (o + 4 + k)) :: (sT, cellA C (o + 3)) :: (sR, cellA C o) :: Γ1) sU =
      some (cellA C (o + 4 + k)) := by simp +decide [Env.get]
  have guN : Env.get ((sU, cellA C (o + 4 + k)) :: (sT, cellA C (o + 3)) :: (sR, cellA C o) :: Γ1) sN =
      some (BitVec.ofNat 64 k) := by
    simp only [Env.get_cons, show sN ≠ sU from by decide, show sN ≠ sT from by decide, show sN ≠ sR from by decide,
      ↓reduceIte]; exact g1n
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv sR, .const 8]) (vv sT) (o + 1)
    (by show o + 1 < B1.length; simp [B1]; omega) (cellA C (o + 3))
    (by simp only [sev, vv, guR, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [show (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, sw_off C o 1]; rfl)
    (by simp only [sev, vv]; exact guT) ?_
  let B2 := B1.set (o + 1) (cellA C (o + 3))
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv sR, .const 16]) (vv sU) (o + 2)
    (by show o + 2 < B2.length; simp [B2, B1]; omega) (cellA C (o + 4 + k))
    (by simp only [sev, vv, guR, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [show (16 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl, sw_off C o 2]; rfl)
    (by simp only [sev, vv]; exact guU) ?_
  let B3 := B2.set (o + 2) (cellA C (o + 4 + k))
  refine specR_heapStoreI (ctxOK_H hok _) (vv sT) (vv sN) (o + 3)
    (by show o + 3 < B3.length; simp [B3, B2, B1]; omega) (BitVec.ofNat 64 k)
    (by simp only [sev, vv]; rw [guT]; rfl) (by simp only [sev, vv]; exact guN) ?_
  let B4 := B3.set (o + 3) (BitVec.ofNat 64 k)
  refine specR_heapStoreI (ctxOK_H hok _) (vv sU) (vv sN) (o + 4 + k)
    (by show o + 4 + k < B4.length; simp [B4, B3, B2, B1]; omega) (BitVec.ofNat 64 k)
    (by simp only [sev, vv]; rw [guU]; rfl) (by simp only [sev, vv]; exact guN) ?_
  let G0 := B4.set (o + 4 + k) (BitVec.ofNat 64 k)
  refine specR_assignI lDh (vv ph) (Enc.idxW h) (by decide) (by
    simp only [sev, vv]; rw [gu _ (hphs _ (by decide)) (hphs _ (by decide)) (hphs _ (by decide)),
      g1f ph hph]; exact gh) ?_
  refine specR_assignI lGk (vv sN) (BitVec.ofNat 64 k) (by decide) (by
    simp only [sev, vv, Env.get_cons, show sN ≠ lDh from by decide, ↓reduceIte]; exact guN) ?_
  have hG0 : G0.length = o + (2 * k + 5) := by simp [G0, B4, B3, B2, B1, hB0]
  have hpG : H1 <+: G0 :=
    sw_prefix_set (sw_prefix_set (sw_prefix_set (sw_prefix_set (sw_prefix_set (List.prefix_append H1 ws)
      _ (by omega) _) _ (by omega) _) _ (by omega) _) _ (by omega) _) _ (by omega) _
  have l1 : B1.length = o + (2 * k + 5) := by simp [B1, hB0]
  have l2 : B2.length = o + (2 * k + 5) := by simp [B2, l1]
  have l3 : B3.length = o + (2 * k + 5) := by simp [B3, l2]
  have l4 : B4.length = o + (2 * k + 5) := by simp [B4, l3]
  refine fill_specS C hok s Γ _ k o ps h h' H1 G0 gfl gdir hwk hlen ho.symm hpG hG0 hfit ?_ ?_ ?_ ?_ ?_
    (by simp [Env.get, show lDh ≠ lGk from by decide]) (by simp [Env.get])
    (by simp only [Env.get_cons, show sT ≠ lGk from by decide, show sT ≠ lDh from by decide, ↓reduceIte]; exact guT)
    (by simp only [Env.get_cons, show sU ≠ lGk from by decide, show sU ≠ lDh from by decide, ↓reduceIte])
    (by simp only [Env.get_cons, show sR ≠ lGk from by decide, show sR ≠ lDh from by decide, ↓reduceIte]; exact guR)
    (fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fr_cons _ _ (by decide) (fr_cons _ _ (by decide)
      (fr_cons _ _ (by decide) g1f)))))
    (fun G Γ' hpre e0 e1 e2 ba bn gR' gT' _ => hk _ G o (o + 4 + k) Γ' hrun (hp1'.trans hpre) gR' gT' e0 e1 e2 ba bn)
  · simp only [G0, B4, B3, B2, B1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · simp only [G0, B4, B3, B2]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  · simp only [G0, B4, B3]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · simp only [G0, B4]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · simp only [G0]
    rw [List.getElem?_set_self (by omega)]

end

end ConPanqueque.T.SW
