import ConPanqueque.T.MemoClear
import ConPanqueque.T.ICache
import ConPanqueque.V.StrHash
import ConPanqueque.V.Decode
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The `instantiateList` cache's code

Three inline blocks over memo region `instL`'s cell array (`T/ICache.lean`), all through one local `x`
that first holds the key's cell offset `16 · icSlot (h, d)` (`icOffE`):

* get: `x := hit * (value + 1)` — one branch-free expression, `optW` of the twin's lookup;
* set: four stores, the key's cell becomes `(h, d, r, G + 1)` (`instLCacheIns`);
* clear: `G := G + 1` (hang if `G` would get near `2^64`).
-/

namespace ConPanqueque.T

variable {σ : Type}

/-! ## Programs -/

def icOffE (eh ed : ExpHOL 64) : ExpHOL 64 :=
  .shift .lsl (.shift .lsr (.op .xor [.panop .mul [eh, .const icM1], .panop .mul [ed, .const icM2]]) (.const 48))
    (.const 4)

def icA (x : MlS) (base : BitVec 64) : ExpHOL 64 := .op .add [.const base, vv x]
def icA8 (x : MlS) (base : BitVec 64) : ExpHOL 64 := .op .add [icA x base, .const 8]
def icGenE (g : VGeo) : ExpHOL 64 := .op .add [.load .one (.const (icGen g)), .const 1]

def icGetE (g : VGeo) (x : MlS) (eh ed : ExpHOL 64) : ExpHOL 64 :=
  .panop .mul [.op .and [.op .and [.cmp .equal (.load .one (icA8 x g.D)) (icGenE g),
      .cmp .equal (.load .one (icA x g.R)) eh], .cmp .equal (.load .one (icA8 x g.R)) ed],
    .op .add [.load .one (icA x g.D), .const 1]]

def icSetC (g : VGeo) (x : MlS) (eh ed ev : ExpHOL 64) : ProgHOL 64 :=
  .seq (.store (icA x g.R) eh) (.seq (.store (icA8 x g.R) ed) (.seq (.store (icA x g.D) ev)
    (.store (icA8 x g.D) (icGenE g))))

def icClearC (g : VGeo) : ProgHOL 64 :=
  .ite (.cmp .equal (.load .one (.const (icGen g))) (.const (BitVec.ofNat 64 (2 ^ 64 - 3)))) hang
    (.store (.const (icGen g)) (icGenE g))

/-- The get: `x := offset; x := hit * (value + 1); rest`. -/
def icGetP (g : VGeo) (x : MlS) (eh ed : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (icOffE eh ed)) (.seq (.assign .local x (icGetE g x eh ed)) rest)

/-- The set: `x := offset; four stores; rest`. -/
def icSetP (g : VGeo) (x : MlS) (eh ed ev : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (icOffE eh ed)) (.seq (icSetC g x eh ed ev) rest)

/-! ## Evaluation -/

theorem sev_icOffE (Γ : Env) (eh ed : ExpHOL 64) (h : EIdx) (d : Nat)
    (heh : sev Γ eh = some (Enc.idxW h)) (hed : sev Γ ed = some (BitVec.ofNat 64 d)) :
    sev Γ (icOffE eh ed) = some (BitVec.ofNat 64 (16 * icSlot (h, d))) := by
  have e1 := slotW_eq h d
  have e2 := off_eq _ (icSlot_lt (h, d))
  simp only [icOffE, sev, heh, hed, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  have h44 : (48 : BitVec 64).toNat = 48 := rfl
  rw [h4, h44, ite_eq_left (by decide), ite_eq_left (by decide), Option.map_some, e1, e2]

theorem ev_vv (t : PState σ) (x : MlS) (w : BitVec 64) (h : t.locals.lookup x = some (.val (.word w))) :
    EV t (vv x) = some (.val (.word w)) := eval_vv t x _ h

theorem ev_icA (t : PState σ) (x : MlS) (base o : BitVec 64) (h : t.locals.lookup x = some (.val (.word o))) :
    EV t (icA x base) = some (.val (.word (base + o))) :=
  eval_add2 t _ _ _ _ (eval_const t base) (eval_vv t x _ h)

theorem ev_icA8 (t : PState σ) (x : MlS) (base o : BitVec 64) (h : t.locals.lookup x = some (.val (.word o))) :
    EV t (icA8 x base) = some (.val (.word (base + o + 8))) :=
  eval_add2 t _ _ _ _ (ev_icA t x base o h) (eval_const t 8)

theorem ev_load (t : PState σ) (e : ExpHOL 64) (a w : BitVec 64) (he : EV t e = some (.val (.word a)))
    (hd : t.memaddrs a) (hm : t.memory a = .word w) : EV t (.load .one e) = some (.val (.word w)) := by
  unfold EV; rw [eval_load_word t e a he hd, hm]

theorem ev_cmpEq (t : PState σ) (l r : ExpHOL 64) (a b : BitVec 64) (hl : EV t l = some (.val (.word a)))
    (hr : EV t r = some (.val (.word b))) :
    EV t (.cmp .equal l r) = some (.val (.word (if a = b then 1 else 0))) := by
  unfold EV; rw [ConsLoop.eval_cmp_of t .equal l r a b hl hr]
  simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]

theorem ev_icGenE (t : PState σ) (g : VGeo) (G : Nat) (hd : t.memaddrs (icGen g))
    (hm : t.memory (icGen g) = .word (BitVec.ofNat 64 G)) :
    EV t (icGenE g) = some (.val (.word (BitVec.ofNat 64 (G + 1)))) := by
  have := eval_add2 t _ _ _ _ (ev_load t (.const (icGen g)) _ _ (eval_const t _) hd hm) (eval_const t 1)
  rw [show BitVec.ofNat 64 (G + 1) = BitVec.ofNat 64 G + 1 by simp [BitVec.ofNat_add]]
  exact this

/-! ## Facts about a cache -/

theorem icell_eq {t : PState σ} {g : VGeo} {j : Nat} {a b v tg a' b' v' tg' : BitVec 64}
    (h1 : ICell t g j a b v tg) (h2 : ICell t g j a' b' v' tg') : a = a' ∧ b = b' ∧ v = v' ∧ tg = tg' := by
  obtain ⟨x1, x2, x3, x4⟩ := h1; obtain ⟨y1, y2, y3, y4⟩ := h2
  rw [x1] at y1; rw [x2] at y2; rw [x3] at y3; rw [x4] at y4
  simp only [HolWordLab.word.injEq] at y1 y2 y3 y4
  exact ⟨y1, y2, y3, y4⟩

theorem ofNat_inj63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- The get's value: `optW` of the lookup. -/
theorem icGet_val (t : PState σ) (g : VGeo) (m : Std.HashMap (EIdx × Nat) EIdx) (hc : ICacheAt t g m)
    (x : MlS) (eh ed : ExpHOL 64) (h : EIdx) (d : Nat) (hd : d < 2 ^ 63)
    (hx : t.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (16 * icSlot (h, d))))))
    (heh : EV t eh = some (.val (.word (Enc.idxW h)))) (hed : EV t ed = some (.val (.word (BitVec.ofNat 64 d)))) :
    EV t (icGetE g x eh ed) = some (.val (.word (optW m[(h, d)]?))) := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := hc
  have hj := icSlot_lt (h, d)
  obtain ⟨a, b, v, tg, hC, hle, hlive⟩ := hcell _ hj
  obtain ⟨ak, ak8, av, av8⟩ := hA _ hj
  obtain ⟨c1, c2, c3, c4⟩ := hC
  have e1 := ev_cmpEq t _ _ _ _ (ev_load t _ _ _ (ev_icA8 t x g.D _ hx) av8 c4) (ev_icGenE t g G hGA hGw)
  have e2 := ev_cmpEq t _ _ _ _ (ev_load t _ _ _ (ev_icA t x g.R _ hx) ak c1) heh
  have e3 := ev_cmpEq t _ _ _ _ (ev_load t _ _ _ (ev_icA8 t x g.R _ hx) ak8 c2) hed
  have e4 := eval_add2 t _ _ _ _ (ev_load t _ _ _ (ev_icA t x g.D _ hx) av c3) (eval_const t 1)
  unfold EV icGetE
  rw [eval_mul2 t _ _ _ _ (eval_and2' t _ _ _ _ (eval_and2' t _ _ _ _ e1 e2) e3) e4]
  congr 3
  cases hm : m[(h, d)]? with
  | some r =>
    obtain ⟨_, hC'⟩ := hent _ r hm
    obtain ⟨ea, eb, ev, et⟩ := icell_eq ⟨c1, c2, c3, c4⟩ hC'
    subst ea eb ev et
    simp [optW, optWG]
  | none =>
    by_cases q1 : tg = BitVec.ofNat 64 (G + 1)
    · by_cases q2 : a = Enc.idxW h
      · by_cases q3 : b = BitVec.ofNat 64 d
        · exfalso
          obtain ⟨k, r, hks, hk2, hkm, ha, hb, _⟩ := hlive q1
          have e1' : k.1 = h := Enc.idxW_inj (ha.symm.trans q2)
          have e2' : k.2 = d := ofNat_inj63 hk2 hd (hb.symm.trans q3)
          have : k = (h, d) := Prod.ext e1' e2'
          subst this; rw [hm] at hkm; cases hkm
        · simp [q3, optW, optWG]
      · simp [q2, optW, optWG]
    · simp [q1, optW, optWG]

/-! ## The set -/

/-- One word of memory overwritten. -/
@[irreducible] def upd (f : BitVec 64 → HolWordLab 64) (a : BitVec 64) (w : HolWordLab 64) : BitVec 64 → HolWordLab 64 :=
  fun c => if c = a then w else f c

theorem upd_eq (f : BitVec 64 → HolWordLab 64) (a : BitVec 64) (w : HolWordLab 64) : upd f a w a = w := by
  unfold upd; simp

theorem upd_ne (f : BitVec 64 → HolWordLab 64) (a c : BitVec 64) (w : HolWordLab 64) (h : c ≠ a) :
    upd f a w c = f c := by unfold upd; simp [h]

theorem store_upd (s : PState σ) (dst src : ExpHOL 64) (a w : BitVec 64)
    (hd : EV s dst = some (.val (.word a))) (hs : EV s src = some (.val (.word w))) (hdom : s.memaddrs a) :
    evaluateHOLFiniteState s (.store dst src) = (none, { s with memory := upd s.memory a (.word w) }) := by
  unfold upd; exact store_word s dst src a w hd hs hdom

theorem tn_ne {a b : BitVec 64} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg BitVec.toNat e)

/-- `icSet_eval` with the offset any expression that reads `d` whatever the memory holds. -/
theorem icSet_evalE (t : PState σ) (g : VGeo) (m : Std.HashMap (EIdx × Nat) EIdx) (hc : ICacheAt t g m)
    (x xh : MlS) (ed : ExpHOL 64) (xv : MlS) (h : EIdx) (d : Nat) (r : EIdx) (hd : d < 2 ^ 63)
    (hx : t.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (16 * icSlot (h, d))))))
    (gh : t.locals.lookup xh = some (.val (.word (Enc.idxW h))))
    (gd : ∀ M : BitVec 64 → HolWordLab 64, EV { t with memory := M } ed = some (.val (.word (BitVec.ofNat 64 d))))
    (gv : t.locals.lookup xv = some (.val (.word (Enc.idxW r)))) :
    ∃ u, evaluateHOLFiniteState t (icSetC g x (vv xh) ed (vv xv)) = (none, u) ∧ u.locals = t.locals ∧
      u.globals = t.globals ∧ u.code = t.code ∧ u.memaddrs = t.memaddrs ∧
      (∀ c, ¬ inR g c → u.memory c = t.memory c) ∧ ICacheAt u g (instLCacheIns m (h, d) r) := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := hc
  have hj := icSlot_lt (h, d)
  generalize hJ : icSlot (h, d) = j at hx hj
  obtain ⟨ak, ak8, av, av8⟩ := hA _ hj
  have ug := hg
  unfold ICGeo at ug
  unfold icN at ug
  have tK := icKey_tn hg hj; have tK8 := icKey8_tn hg hj; have tV := icVal_tn hg hj; have tV8 := icVal8_tn hg hj
  have tG := icGen_tn hg
  unfold icN at hj tG
  -- the four stores
  let m1 := upd t.memory (icKey g j) (.word (Enc.idxW h))
  let m2 := upd m1 (icKey g j + 8) (.word (BitVec.ofNat 64 d))
  let m3 := upd m2 (icVal g j) (.word (Enc.idxW r))
  let m4 := upd m3 (icVal g j + 8) (.word (BitVec.ofNat 64 (G + 1)))
  have s1 : evaluateHOLFiniteState t (.store (icA x g.R) (vv xh)) = (none, { t with memory := m1 }) :=
    store_upd t _ _ _ _ (ev_icA t x g.R _ hx) (eval_vv t xh _ gh) ak
  have s2 : evaluateHOLFiniteState { t with memory := m1 } (.store (icA8 x g.R) ed) =
      (none, { t with memory := m2 }) :=
    store_upd _ _ _ _ _ (ev_icA8 { t with memory := m1 } x g.R _ hx) (gd m1) ak8
  have s3 : evaluateHOLFiniteState { t with memory := m2 } (.store (icA x g.D) (vv xv)) =
      (none, { t with memory := m3 }) :=
    store_upd _ _ _ _ _ (ev_icA { t with memory := m2 } x g.D _ hx) (eval_vv { t with memory := m2 } xv _ gv) av
  have nG1 : icGen g ≠ icVal g j := tn_ne (by rw [tG, tV]; omega)
  have nG2 : icGen g ≠ icKey g j + 8 := tn_ne (by rw [tG, tK8]; omega)
  have nG3 : icGen g ≠ icKey g j := tn_ne (by rw [tG, tK]; omega)
  have nG4 : icGen g ≠ icVal g j + 8 := tn_ne (by rw [tG, tV8]; omega)
  have hGen3 : m3 (icGen g) = .word (BitVec.ofNat 64 G) := by
    simp only [m3, m2, m1]; rw [upd_ne _ _ _ _ nG1, upd_ne _ _ _ _ nG2, upd_ne _ _ _ _ nG3]; exact hGw
  have s4 : evaluateHOLFiniteState { t with memory := m3 } (.store (icA8 x g.D) (icGenE g)) =
      (none, { t with memory := m4 }) :=
    store_upd _ _ _ _ _ (ev_icA8 { t with memory := m3 } x g.D _ hx)
      (ev_icGenE { t with memory := m3 } g G hGA hGen3) av8
  refine ⟨{ t with memory := m4 }, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold icSetC
    rw [seq_normal _ s1, seq_normal _ s2, seq_normal _ s3, s4]
  · intro c hc
    have n1 : c ≠ icKey g j := fun e => hc (e ▸ inR_icKey hg (by unfold icN; omega))
    have n2 : c ≠ icKey g j + 8 := fun e => hc (e ▸ inR_icKey8 hg (by unfold icN; omega))
    have n3 : c ≠ icVal g j := fun e => hc (e ▸ inR_icVal hg (by unfold icN; omega))
    have n4 : c ≠ icVal g j + 8 := fun e => hc (e ▸ inR_icVal8 hg (by unfold icN; omega))
    show m4 c = t.memory c
    simp only [m4, m3, m2, m1]
    rw [upd_ne _ _ _ _ n4, upd_ne _ _ _ _ n3, upd_ne _ _ _ _ n2, upd_ne _ _ _ _ n1]
  -- other cells keep their words
  have hother : ∀ j', j' < icN → j' ≠ j → ∀ a b v tg, ICell t g j' a b v tg →
      ICell ({ t with memory := m4 } : PState σ) g j' a b v tg := by
    intro j' hj' hne a b v tg ⟨c1, c2, c3, c4⟩
    have uK := icKey_tn hg hj'; have uK8 := icKey8_tn hg hj'; have uV := icVal_tn hg hj'
    have uV8 := icVal8_tn hg hj'
    unfold icN at hj'
    have d2 : 16 * j' ≠ 16 * j := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uK, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uK, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uK, tK8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uK, tK]; omega))]; exact c1
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uK8, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uK8, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uK8, tK8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uK8, tK]; omega))]; exact c2
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uV, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uV, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uV, tK8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uV, tK]; omega))]; exact c3
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uV8, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uV8, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uV8, tK8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uV8, tK]; omega))]; exact c4
  have hnew : ICell ({ t with memory := m4 } : PState σ) g j (Enc.idxW h) (BitVec.ofNat 64 d) (Enc.idxW r)
      (BitVec.ofNat 64 (G + 1)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [tK, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [tK, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [tK, tK8]; omega)), upd_eq]
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [tK8, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [tK8, tV]; omega)), upd_eq]
    · show m4 _ = _; simp only [m4, m3, m2, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [tV, tV8]; omega)), upd_eq]
    · show m4 _ = _; simp only [m4]; rw [upd_eq]
  have hGen4 : m4 (icGen g) = .word (BitVec.ofNat 64 G) := by
    simp only [m4]; rw [upd_ne _ _ _ _ nG4]; exact hGen3
  -- the twin's map after the insert
  have hslot : ∀ k : EIdx × Nat, icSlot k ≠ j → (instLSlot k != instLSlot (h, d)) = true := by
    intro k hk
    simp only [bne_iff_ne, ne_eq]
    intro e; apply hk; rw [← hJ]; unfold icSlot; rw [e]
  have hlook : ∀ k, (instLCacheIns m (h, d) r)[k]? =
      if k = (h, d) then some r else if icSlot k = j then none else m[k]? := by
    intro k
    unfold instLCacheIns
    rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_filter']
    by_cases e : k = (h, d)
    · subst e; simp
    · have e' : ((h, d) == k) = false := by simpa using fun x => e x.symm
      rw [e']; simp only [Bool.false_eq_true, ↓reduceIte, e]
      by_cases es : icSlot k = j
      · simp only [es, ↓reduceIte]
        cases m[k]? with
        | none => rfl
        | some v =>
          simp only [Option.filter_some, bne_iff_ne, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false,
            Decidable.not_not]
          unfold icSlot at es hJ; apply UInt64.toNat_inj.mp; rw [es, hJ]
      · simp only [es, ↓reduceIte]
        cases m[k]? with
        | none => rfl
        | some v => simp [hslot k es]
  refine ⟨hg, fun j' hj' => hA j' hj', hGA, G, hG, hGen4, fun j' hj' => ?_, fun k r' hk => ?_⟩
  · by_cases e : j' = j
    · subst e
      refine ⟨_, _, _, _, hnew, by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _, fun _ => ⟨(h, d), r, hJ, hd, ?_,
        rfl, rfl, rfl⟩⟩
      rw [hlook]; simp
    · obtain ⟨a, b, v, tg, hC, hle, hlive⟩ := hcell j' hj'
      refine ⟨a, b, v, tg, hother j' hj' e a b v tg hC, hle, fun ht => ?_⟩
      obtain ⟨k, r', hks, hk2, hkm, ha, hb, hv⟩ := hlive ht
      refine ⟨k, r', hks, hk2, ?_, ha, hb, hv⟩
      rw [hlook]
      have hk' : k ≠ (h, d) := by intro e'; subst e'; exact e (hks.symm.trans hJ)
      rw [ite_eq_right hk', ite_eq_right (by rw [hks]; exact e), hkm]
  · rw [hlook] at hk
    by_cases e : k = (h, d)
    · subst e; rw [ite_eq_left rfl] at hk; cases hk
      exact ⟨hd, by rw [hJ]; exact hnew⟩
    · rw [ite_eq_right e] at hk
      by_cases es : icSlot k = j
      · rw [ite_eq_left es] at hk; cases hk
      · rw [ite_eq_right es] at hk
        obtain ⟨hk2, hC⟩ := hent k r' hk
        exact ⟨hk2, hother _ (icSlot_lt k) es _ _ _ _ hC⟩

/-! ## The clear -/

theorem icSet_eval (t : PState σ) (g : VGeo) (m : Std.HashMap (EIdx × Nat) EIdx) (hc : ICacheAt t g m)
    (x xh xd xv : MlS) (h : EIdx) (d : Nat) (r : EIdx) (hd : d < 2 ^ 63)
    (hx : t.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (16 * icSlot (h, d))))))
    (gh : t.locals.lookup xh = some (.val (.word (Enc.idxW h))))
    (gd : t.locals.lookup xd = some (.val (.word (BitVec.ofNat 64 d))))
    (gv : t.locals.lookup xv = some (.val (.word (Enc.idxW r)))) :
    ∃ u, evaluateHOLFiniteState t (icSetC g x (vv xh) (vv xd) (vv xv)) = (none, u) ∧ u.locals = t.locals ∧
      u.globals = t.globals ∧ u.code = t.code ∧ u.memaddrs = t.memaddrs ∧
      (∀ c, ¬ inR g c → u.memory c = t.memory c) ∧ ICacheAt u g (instLCacheIns m (h, d) r) :=
  icSet_evalE t g m hc x xh (vv xd) xv h d r hd hx gh (fun M => eval_vv { t with memory := M } xd _ gd) gv

theorem icClear_eval (t : PState σ) (g : VGeo) (m : Std.HashMap (EIdx × Nat) EIdx) (hc : ICacheAt t g m) :
    Stop (evaluateHOLFiniteState t (icClearC g)).1 ∨
    ∃ u, evaluateHOLFiniteState t (icClearC g) = (none, u) ∧ u.locals = t.locals ∧
      u.globals = t.globals ∧ u.code = t.code ∧ u.memaddrs = t.memaddrs ∧
      (∀ c, ¬ inR g c → u.memory c = t.memory c) ∧ ICacheAt u g ∅ := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := hc
  have ec := ev_cmpEq t _ _ _ _ (ev_load t (.const (icGen g)) _ _ (eval_const t _) hGA hGw)
    (eval_const t (BitVec.ofNat 64 (2 ^ 64 - 3)))
  unfold icClearC
  rw [ite_word t _ _ _ _ ec]
  by_cases e : BitVec.ofNat 64 G = BitVec.ofNat 64 (2 ^ 64 - 3)
  · left; rw [ite_eq_left e, ite_eq_left (by decide)]; exact hang_stop t
  right
  rw [ite_eq_right e, ite_eq_right (by decide)]
  have hG3 : G + 3 < 2 ^ 64 := by
    have : G ≠ 2 ^ 64 - 3 := fun x => e (by rw [x])
    omega
  let mu := upd t.memory (icGen g) (.word (BitVec.ofNat 64 (G + 1)))
  have tG := icGen_tn hg
  have ug := hg
  unfold ICGeo at ug
  unfold icN at ug
  refine ⟨{ t with memory := mu }, store_upd t _ _ _ _ (eval_const t _) (ev_icGenE t g G hGA hGw) hGA, rfl, rfl, rfl,
    rfl, ?_, ?_⟩
  · intro c hc
    show mu c = t.memory c
    simp only [mu]
    exact upd_ne _ _ _ _ (fun x => hc (by rw [x]; exact inR_icGen hg))
  have hcl : ∀ j, j < icN → ∀ a b v tg, ICell t g j a b v tg → ICell ({ t with memory := mu } : PState σ) g j a b v tg := by
    intro j hj a b v tg ⟨c1, c2, c3, c4⟩
    have uK := icKey_tn hg hj; have uK8 := icKey8_tn hg hj; have uV := icVal_tn hg hj
    have uV8 := icVal8_tn hg hj
    unfold icN at hj tG
    refine ⟨?_, ?_, ?_, ?_⟩
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uK, tG]; omega))]; exact c1
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uK8, tG]; omega))]; exact c2
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uV, tG]; omega))]; exact c3
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uV8, tG]; omega))]; exact c4
  refine ⟨hg, hA, hGA, G + 1, by omega, by show mu _ = _; simp only [mu]; rw [upd_eq], fun j hj => ?_, fun k r hk => by simp at hk⟩
  obtain ⟨a, b, v, tg, hC, hle, _⟩ := hcell j hj
  refine ⟨a, b, v, tg, hcl j hj a b v tg hC, by omega, fun ht => ?_⟩
  exfalso
  have := congrArg BitVec.toNat ht
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-! ## In a caller -/

theorem inv_shadow {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {t : PState σ} (x : MlS)
    (v w : BitVec 64) (h : Inv C s ((x, v) :: (x, w) :: Γ) M D t) : Inv C s ((x, v) :: Γ) [] D t := by
  refine ⟨h.sr, fun y u hy => h.env y u ?_, fun _ _ hm => absurd hm (by simp), h.decl⟩
  by_cases e : y = x
  · simp only [Env.get, e, ↓reduceIte] at hy ⊢; exact hy
  · simp only [Env.get, e, ↓reduceIte] at hy ⊢; exact hy

/-- The twin's `instLGet`, as the cache's get. -/
theorem specR_icGetI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x xh xd : MlS) (hxh : xh ≠ x) (hxd : xd ≠ x) (h : EIdx) (d : Nat) (hd : d < 2 ^ 63) (hx : x ∈ D)
    (gh : Γ.get xh = some (Enc.idxW h)) (gd : Γ.get xd = some (BitVec.ofNat 64 d))
    (hk : ∀ r, SpecR (Inv C s ((x, optW r) :: Γ) [] D) rest s (k r) R) :
    SpecR (Inv C s Γ M D) (icGetP (C.mg (.e .instL)) x (vv xh) (vv xd) rest) s (instLGet (h, d) >>= k) R := by
  have run : (instLGet (h, d) >>= k) s = k (memoSel .instL s.memos)[(h, d)]? s := rfl
  refine specR_congr run ?_
  unfold icGetP
  refine specR_assignI x (icOffE (vv xh) (vv xd)) _ hx
    (sev_icOffE Γ _ _ h d (by simp [sev, vv, gh]) (by simp [sev, vv, gd])) ?_
  refine specR_pre_assign x _ (fun _ => optW (memoSel .instL s.memos)[(h, d)]?) (fun t ht => ?_)
    (fun t ht => ht.decl x hx) (fun t ht => inv_set ht x _)
    (specR_mono (hk _) (fun t ht => inv_shadow x _ _ ht) (fun _ _ _ _ h => h))
  have hc : ICacheAt t (C.mg (.e .instL)) (memoSel .instL s.memos) := ht.sr.memo .instL
  exact icGet_val t _ _ hc x (vv xh) (vv xd) h d hd (ht.env x _ (by simp [Env.get]))
    (ev_vv t xh _ (ht.env xh _ (by simp [Env.get, hxh, gh]))) (ev_vv t xd _ (ht.env xd _ (by simp [Env.get, hxd, gd])))

/-- `SR` after the cache region alone changed. -/
theorem sr_icache {C : Ctx} (hok : CtxOK C) {s : AState} {t u : PState σ} (hsr : SR C s t)
    (m' : Std.HashMap (EIdx × Nat) EIdx)
    (hfr : ∀ c, ¬ inR (C.mg (.e .instL)) c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs)
    (hg : u.globals = t.globals) (hc : u.code = t.code) (hcache : ICacheAt u (C.mg (.e .instL)) m') :
    SR C { s with memos := memoUpd .instL s.memos m' } u :=
  sr_upd_region hok (.e .instL) hsr hfr hd hg hc rfl rfl
    (fun k' e => memoSel_upd_ne .instL k' (fun x => e (by rw [x])) _ _)
    (fun k' _ => memoSelN_upd k' .instL _ _)
    (fun k' e => by
      injection e with e; subst e
      show MemoAtE .instL _ _ _ (memoSel .instL (memoUpd .instL s.memos _)); rw [memoSel_upd_same]; exact hcache)
    (fun k' e => by simp at e)
    (fun _ _ => mirrorEq_refl _) (fun _ e => by simp at e)
    (fun _ _ => by simp) (fun _ => by simp) (mirrorEq_refl _) (cachesOK_congr hsr.cok rfl ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The twin's `instLSet`, as the cache's set. -/
theorem specR_icSetI {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x xh xd xv : MlS) (hxh : xh ≠ x) (hxd : xd ≠ x) (hxv : xv ≠ x) (h : EIdx) (d : Nat) (r : EIdx)
    (hd : d < 2 ^ 63) (hx : x ∈ D)
    (gh : Γ.get xh = some (Enc.idxW h)) (gd : Γ.get xd = some (BitVec.ofNat 64 d))
    (gv : Γ.get xv = some (Enc.idxW r))
    (hk : SpecR (Inv C { s with memos := memoUpd .instL s.memos (instLCacheIns (memoSel .instL s.memos) (h, d) r) }
      ((x, BitVec.ofNat 64 (16 * icSlot (h, d))) :: Γ) [] D) rest
      { s with memos := memoUpd .instL s.memos (instLCacheIns (memoSel .instL s.memos) (h, d) r) } (k ()) R) :
    SpecR (Inv C s Γ M D) (icSetP (C.mg (.e .instL)) x (vv xh) (vv xd) (vv xv) rest) s (instLSet (h, d) r >>= k) R := by
  unfold icSetP
  refine specR_assignI x _ _ hx (sev_icOffE Γ _ _ h d (by simp [sev, vv, gh]) (by simp [sev, vv, gd])) ?_
  refine specR_bind (Q1 := fun _ s'' t =>
      s'' = { s with memos := memoUpd .instL s.memos (instLCacheIns (memoSel .instL s.memos) (h, d) r) } ∧
      Inv C { s with memos := memoUpd .instL s.memos (instLCacheIns (memoSel .instL s.memos) (h, d) r) }
        ((x, BitVec.ofNat 64 (16 * icSlot (h, d))) :: Γ) [] D t) ?_ (fun a s'' => ?_)
  · intro t ht
    have hc : ICacheAt t (C.mg (.e .instL)) (memoSel .instL s.memos) := ht.sr.memo .instL
    obtain ⟨u, he, hloc, hglob, hcode, hdom, hout, hc'⟩ := icSet_eval t _ _ hc x xh xd xv h d r hd
      (ht.env x _ (by simp [Env.get])) (ht.env xh _ (by simp [Env.get, hxh, gh]))
      (ht.env xd _ (by simp [Env.get, hxd, gd])) (ht.env xv _ (by simp [Env.get, hxv, gv]))
    right
    rw [he]
    refine ⟨rfl, (), _, rfl, rfl, sr_icache hok ht.sr _ hout hdom hglob hcode hc', fun y w hy => ?_,
      fun _ _ hm => absurd hm (by simp), fun y hy => ?_⟩
    · show u.locals.lookup y = _; rw [hloc]; exact ht.env y w hy
    · show ∃ w, u.locals.lookup y = _; rw [hloc]; exact ht.decl y hy
  · intro t ⟨e, ht⟩; subst e; cases a; exact hk t ht

/-- The twin's `instLClear`, as the cache's clear. -/
theorem specR_icClearI {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hj : lJ0 ∈ D)
    (hk : SpecR (Inv C { s with memos := memoUpd .instL s.memos ∅ } (Γ.kill [lJ0]) [] D) rest
      { s with memos := memoUpd .instL s.memos ∅ } (k ()) R) :
    SpecR (Inv C s Γ M D) (.seq (icClearC (C.mg (.e .instL))) rest) s (instLClear >>= k) R := by
  refine specR_bind (Q1 := fun _ s'' t => s'' = { s with memos := memoUpd .instL s.memos ∅ } ∧
      Inv C { s with memos := memoUpd .instL s.memos ∅ } (Γ.kill [lJ0]) [] D t) ?_ (fun a s'' => ?_)
  · intro t ht
    have hc : ICacheAt t (C.mg (.e .instL)) (memoSel .instL s.memos) := ht.sr.memo .instL
    rcases icClear_eval t _ _ hc with hs | ⟨u, he, hloc, hglob, hcode, hdom, hout, hc'⟩
    · exact Or.inl hs
    right
    rw [he]
    refine ⟨rfl, (), _, rfl, rfl, inv_after_clear ht (sr_icache hok ht.sr _ hout hdom hglob hcode hc')
      (fun y _ => by rw [hloc]) ?_⟩
    rw [hloc]; exact ht.decl lJ0 hj
  · intro t ⟨e, ht⟩; subst e; cases a; exact hk t ht

end ConPanqueque.T
