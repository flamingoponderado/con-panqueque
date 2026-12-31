import ConPanqueque.T.ICacheOps
import ConPanqueque.T.MemoN
import ConPanqueque.T.OCache
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The open-depth cache's code

Three inline blocks over memo region `od`'s cell array (`T/OCache.lean`), through one local `x` that first
holds the key's cell offset `16 · ocSlot h` (`ocOffE`):

* get: `x := hit * (value + 1)` — one branch-free expression, `optWG natW` of the twin's lookup;
* set: three stores, the key's cell becomes `(h, r, G + 1)` (`odCacheIns`);
* clear: `G := G + 1` (the `instantiateList` cache's `icClearC`).
-/

namespace ConPanqueque.T

variable {σ : Type}

/-! ## Programs -/

def ocOffE (eh : ExpHOL 64) : ExpHOL 64 :=
  .shift .lsl (.shift .lsr (.panop .mul [eh, .const icM1]) (.const 48)) (.const 4)

def ocGetE (g : VGeo) (x : MlS) (eh : ExpHOL 64) : ExpHOL 64 :=
  .panop .mul [.op .and [.cmp .equal (.load .one (icA8 x g.D)) (icGenE g), .cmp .equal (.load .one (icA x g.R)) eh],
    .op .add [.load .one (icA x g.D), .const 1]]

def ocSetC (g : VGeo) (x : MlS) (eh ev : ExpHOL 64) : ProgHOL 64 :=
  .seq (.store (icA x g.R) eh) (.seq (.store (icA x g.D) ev) (.store (icA8 x g.D) (icGenE g)))

/-- The get: `x := offset; x := hit * (value + 1); rest`. -/
def ocGetP (g : VGeo) (x : MlS) (eh : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (ocOffE eh)) (.seq (.assign .local x (ocGetE g x eh)) rest)

/-- The set: `x := offset; three stores; rest`. -/
def ocSetP (g : VGeo) (x : MlS) (eh ev : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (ocOffE eh)) (.seq (ocSetC g x eh ev) rest)

/-! ## Evaluation -/

theorem ocSlotW_eq (h : EIdx) :
    (Enc.idxW h * icM1) >>> (48 : Nat) = BitVec.ofNat 64 (ocSlot h) := by
  have e := slotW_eq h 0
  simpa [ocSlot] using e

theorem sev_ocOffE (Γ : Env) (eh : ExpHOL 64) (h : EIdx) (heh : sev Γ eh = some (Enc.idxW h)) :
    sev Γ (ocOffE eh) = some (BitVec.ofNat 64 (16 * ocSlot h)) := by
  have e1 := ocSlotW_eq h
  have e2 := off_eq _ (ocSlot_lt h)
  simp only [ocOffE, sev, heh, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  have h44 : (48 : BitVec 64).toNat = 48 := rfl
  rw [h4, h44, ite_eq_left (by decide), ite_eq_left (by decide), Option.map_some, e1, e2]

theorem ocell_eq {t : PState σ} {g : VGeo} {j : Nat} {a v tg a' v' tg' : BitVec 64}
    (h1 : OCell t g j a v tg) (h2 : OCell t g j a' v' tg') : a = a' ∧ v = v' ∧ tg = tg' := by
  obtain ⟨x1, x3, x4⟩ := h1; obtain ⟨y1, y3, y4⟩ := h2
  rw [x1] at y1; rw [x3] at y3; rw [x4] at y4
  simp only [HolWordLab.word.injEq] at y1 y3 y4
  exact ⟨y1, y3, y4⟩

/-- The get's value: `optWG natW` of the lookup. -/
theorem ocGet_val (t : PState σ) (g : VGeo) (m : Std.HashMap EIdx Nat) (hc : OCacheAt t g m)
    (x : MlS) (eh : ExpHOL 64) (h : EIdx)
    (hx : t.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (16 * ocSlot h)))))
    (heh : EV t eh = some (.val (.word (Enc.idxW h)))) :
    EV t (ocGetE g x eh) = some (.val (.word (optWG natW m[h]?))) := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := hc
  have hj := ocSlot_lt h
  obtain ⟨a, v, tg, hC, hle, hlive⟩ := hcell _ hj
  obtain ⟨ak, av, av8⟩ := hA _ hj
  obtain ⟨c1, c3, c4⟩ := hC
  have e1 := ev_cmpEq t _ _ _ _ (ev_load t _ _ _ (ev_icA8 t x g.D _ hx) av8 c4) (ev_icGenE t g G hGA hGw)
  have e2 := ev_cmpEq t _ _ _ _ (ev_load t _ _ _ (ev_icA t x g.R _ hx) ak c1) heh
  have e4 := eval_add2 t _ _ _ _ (ev_load t _ _ _ (ev_icA t x g.D _ hx) av c3) (eval_const t 1)
  unfold EV ocGetE
  rw [eval_mul2 t _ _ _ _ (eval_and2' t _ _ _ _ e1 e2) e4]
  congr 3
  cases hm : m[h]? with
  | some r =>
    obtain ⟨_, hC'⟩ := hent _ r hm
    obtain ⟨ea, ev, et⟩ := ocell_eq ⟨c1, c3, c4⟩ hC'
    subst ea ev et
    simp [optWG, natW]
  | none =>
    by_cases q1 : tg = BitVec.ofNat 64 (G + 1)
    · by_cases q2 : a = Enc.idxW h
      · exfalso
        obtain ⟨k, r, hks, hkm, _, ha, _⟩ := hlive q1
        have e1' : k = h := Enc.idxW_inj (ha.symm.trans q2)
        subst e1'; rw [hm] at hkm; cases hkm
      · simp [q2, optWG]
    · simp [q1, optWG]

/-! ## The set -/

theorem ocSet_eval (t : PState σ) (g : VGeo) (m : Std.HashMap EIdx Nat) (hc : OCacheAt t g m)
    (x xh xv : MlS) (h : EIdx) (r : Nat) (hr : r < 2 ^ 63)
    (hx : t.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (16 * ocSlot h)))))
    (gh : t.locals.lookup xh = some (.val (.word (Enc.idxW h))))
    (gv : t.locals.lookup xv = some (.val (.word (natW r)))) :
    ∃ u, evaluateHOLFiniteState t (ocSetC g x (vv xh) (vv xv)) = (none, u) ∧ u.locals = t.locals ∧
      u.globals = t.globals ∧ u.code = t.code ∧ u.memaddrs = t.memaddrs ∧
      (∀ c, ¬ inR g c → u.memory c = t.memory c) ∧ OCacheAt u g (odCacheIns m h r) := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := hc
  have hj := ocSlot_lt h
  generalize hJ : ocSlot h = j at hx hj
  obtain ⟨ak, av, av8⟩ := hA _ hj
  have ug := hg
  unfold ICGeo at ug
  unfold icN at ug
  have tK := icKey_tn hg hj; have tV := icVal_tn hg hj; have tV8 := icVal8_tn hg hj
  have tG := icGen_tn hg
  unfold icN at hj tG
  let m1 := upd t.memory (icKey g j) (.word (Enc.idxW h))
  let m3 := upd m1 (icVal g j) (.word (natW r))
  let m4 := upd m3 (icVal g j + 8) (.word (BitVec.ofNat 64 (G + 1)))
  have s1 : evaluateHOLFiniteState t (.store (icA x g.R) (vv xh)) = (none, { t with memory := m1 }) :=
    store_upd t _ _ _ _ (ev_icA t x g.R _ hx) (eval_vv t xh _ gh) ak
  have s3 : evaluateHOLFiniteState { t with memory := m1 } (.store (icA x g.D) (vv xv)) =
      (none, { t with memory := m3 }) :=
    store_upd _ _ _ _ _ (ev_icA { t with memory := m1 } x g.D _ hx) (eval_vv { t with memory := m1 } xv _ gv) av
  have nG1 : icGen g ≠ icVal g j := tn_ne (by rw [tG, tV]; omega)
  have nG3 : icGen g ≠ icKey g j := tn_ne (by rw [tG, tK]; omega)
  have nG4 : icGen g ≠ icVal g j + 8 := tn_ne (by rw [tG, tV8]; omega)
  have hGen3 : m3 (icGen g) = .word (BitVec.ofNat 64 G) := by
    simp only [m3, m1]; rw [upd_ne _ _ _ _ nG1, upd_ne _ _ _ _ nG3]; exact hGw
  have s4 : evaluateHOLFiniteState { t with memory := m3 } (.store (icA8 x g.D) (icGenE g)) =
      (none, { t with memory := m4 }) :=
    store_upd _ _ _ _ _ (ev_icA8 { t with memory := m3 } x g.D _ hx)
      (ev_icGenE { t with memory := m3 } g G hGA hGen3) av8
  refine ⟨{ t with memory := m4 }, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold ocSetC
    rw [seq_normal _ s1, seq_normal _ s3, s4]
  · intro c hc
    have n1 : c ≠ icKey g j := fun e => hc (e ▸ inR_icKey hg (by unfold icN; omega))
    have n3 : c ≠ icVal g j := fun e => hc (e ▸ inR_icVal hg (by unfold icN; omega))
    have n4 : c ≠ icVal g j + 8 := fun e => hc (e ▸ inR_icVal8 hg (by unfold icN; omega))
    show m4 c = t.memory c
    simp only [m4, m3, m1]
    rw [upd_ne _ _ _ _ n4, upd_ne _ _ _ _ n3, upd_ne _ _ _ _ n1]
  have hother : ∀ j', j' < icN → j' ≠ j → ∀ a v tg, OCell t g j' a v tg →
      OCell ({ t with memory := m4 } : PState σ) g j' a v tg := by
    intro j' hj' hne a v tg ⟨c1, c3, c4⟩
    have uK := icKey_tn hg hj'; have uV := icVal_tn hg hj'
    have uV8 := icVal8_tn hg hj'
    unfold icN at hj'
    refine ⟨?_, ?_, ?_⟩
    · show m4 _ = _; simp only [m4, m3, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uK, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uK, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uK, tK]; omega))]; exact c1
    · show m4 _ = _; simp only [m4, m3, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uV, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uV, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uV, tK]; omega))]; exact c3
    · show m4 _ = _; simp only [m4, m3, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [uV8, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [uV8, tV]; omega)),
        upd_ne _ _ _ _ (tn_ne (by rw [uV8, tK]; omega))]; exact c4
  have hnew : OCell ({ t with memory := m4 } : PState σ) g j (Enc.idxW h) (natW r)
      (BitVec.ofNat 64 (G + 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · show m4 _ = _; simp only [m4, m3, m1]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [tK, tV8]; omega)), upd_ne _ _ _ _ (tn_ne (by rw [tK, tV]; omega)), upd_eq]
    · show m4 _ = _; simp only [m4, m3]
      rw [upd_ne _ _ _ _ (tn_ne (by rw [tV, tV8]; omega)), upd_eq]
    · show m4 _ = _; simp only [m4]; rw [upd_eq]
  have hGen4 : m4 (icGen g) = .word (BitVec.ofNat 64 G) := by
    simp only [m4]; rw [upd_ne _ _ _ _ nG4]; exact hGen3
  have hslot : ∀ k : EIdx, ocSlot k ≠ j → (odSlot k != odSlot h) = true := by
    intro k hk
    simp only [bne_iff_ne, ne_eq]
    intro e; apply hk; rw [← hJ]; unfold ocSlot icSlot; rw [← odSlot_eq, ← odSlot_eq, e]
  have hlook : ∀ k, (odCacheIns m h r)[k]? =
      if k = h then some r else if ocSlot k = j then none else m[k]? := by
    intro k
    unfold odCacheIns
    rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_filter']
    by_cases e : k = h
    · subst e; simp
    · have e' : (h == k) = false := by simpa using fun x => e x.symm
      rw [e']; simp only [Bool.false_eq_true, ↓reduceIte, e]
      by_cases es : ocSlot k = j
      · simp only [es, ↓reduceIte]
        cases m[k]? with
        | none => rfl
        | some v =>
          simp only [Option.filter_some, bne_iff_ne, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false,
            Decidable.not_not]
          unfold ocSlot icSlot at es hJ; rw [odSlot_eq, odSlot_eq]; apply UInt64.toNat_inj.mp; rw [es, hJ]
      · simp only [es, ↓reduceIte]
        cases m[k]? with
        | none => rfl
        | some v => simp [hslot k es]
  refine ⟨hg, fun j' hj' => hA j' hj', hGA, G, hG, hGen4, fun j' hj' => ?_, fun k r' hk => ?_⟩
  · by_cases e : j' = j
    · subst e
      refine ⟨_, _, _, hnew, by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _, fun _ => ⟨h, r, hJ, ?_, hr,
        rfl, rfl⟩⟩
      rw [hlook]; simp
    · obtain ⟨a, v, tg, hC, hle, hlive⟩ := hcell j' hj'
      refine ⟨a, v, tg, hother j' hj' e a v tg hC, hle, fun ht => ?_⟩
      obtain ⟨k, r', hks, hkm, hr', ha, hv⟩ := hlive ht
      refine ⟨k, r', hks, ?_, hr', ha, hv⟩
      rw [hlook]
      have hk' : k ≠ h := by intro e'; subst e'; exact e (hks.symm.trans hJ)
      rw [ite_eq_right hk', ite_eq_right (by rw [hks]; exact e), hkm]
  · rw [hlook] at hk
    by_cases e : k = h
    · subst e; rw [ite_eq_left rfl] at hk; cases hk
      exact ⟨hr, by rw [hJ]; exact hnew⟩
    · rw [ite_eq_right e] at hk
      by_cases es : ocSlot k = j
      · rw [ite_eq_left es] at hk; cases hk
      · rw [ite_eq_right es] at hk
        obtain ⟨hk2, hC⟩ := hent k r' hk
        exact ⟨hk2, hother _ (ocSlot_lt k) es _ _ _ hC⟩

/-! ## The clear -/

theorem ocClear_eval (t : PState σ) (g : VGeo) (m : Std.HashMap EIdx Nat) (hc : OCacheAt t g m) :
    Stop (evaluateHOLFiniteState t (icClearC g)).1 ∨
    ∃ u, evaluateHOLFiniteState t (icClearC g) = (none, u) ∧ u.locals = t.locals ∧
      u.globals = t.globals ∧ u.code = t.code ∧ u.memaddrs = t.memaddrs ∧
      (∀ c, ¬ inR g c → u.memory c = t.memory c) ∧ OCacheAt u g ∅ := by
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
  have hcl : ∀ j, j < icN → ∀ a v tg, OCell t g j a v tg → OCell ({ t with memory := mu } : PState σ) g j a v tg := by
    intro j hj a v tg ⟨c1, c3, c4⟩
    have uK := icKey_tn hg hj; have uV := icVal_tn hg hj
    have uV8 := icVal8_tn hg hj
    unfold icN at hj tG
    refine ⟨?_, ?_, ?_⟩
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uK, tG]; omega))]; exact c1
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uV, tG]; omega))]; exact c3
    · show mu _ = _; simp only [mu]; rw [upd_ne _ _ _ _ (tn_ne (by rw [uV8, tG]; omega))]; exact c4
  refine ⟨hg, hA, hGA, G + 1, by omega, by show mu _ = _; simp only [mu]; rw [upd_eq], fun j hj => ?_, fun k r hk => by simp at hk⟩
  obtain ⟨a, v, tg, hC, hle, _⟩ := hcell j hj
  refine ⟨a, v, tg, hcl j hj a v tg hC, by omega, fun ht => ?_⟩
  exfalso
  have := congrArg BitVec.toNat ht
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-! ## In a caller -/

theorem sr_ocache {C : Ctx} (hok : CtxOK C) {s : AState} {t u : PState σ} (hsr : SR C s t)
    (m' : Std.HashMap EIdx Nat)
    (hfr : ∀ c, ¬ inR (C.mg (.n .od)) c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs)
    (hg : u.globals = t.globals) (hc : u.code = t.code) (hcache : OCacheAt u (C.mg (.n .od)) m') :
    SR C { s with memos := memoUpdN .od s.memos m' } u :=
  sr_upd_region hok (.n .od) hsr hfr hd hg hc rfl rfl
    (fun k' _ => memoSel_updN k' .od _ _)
    (fun k' e => memoSelN_upd_ne .od k' (fun x => e (by rw [x])) _ _)
    (fun k' e => by simp at e)
    (fun k' e => by
      injection e with e; subst e
      show MemoAtNE .od _ _ _ (memoSelN .od (memoUpdN .od s.memos _)); rw [memoSelN_upd_same]; exact hcache)
    (fun _ _ => mirrorEq_refl _) (fun _ e => by simp at e)
    (fun _ _ => by simp) (fun _ => by simp) (mirrorEq_refl _) (cachesOK_congr hsr.cok rfl ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The twin's `odGet`, as the cache's get. -/
theorem specR_ocGetI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option Nat → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x xh : MlS) (hxh : xh ≠ x) (h : EIdx) (hx : x ∈ D)
    (gh : Γ.get xh = some (Enc.idxW h))
    (hk : ∀ r, (∀ n, r = some n → n < 2 ^ 63) → SpecR (Inv C s ((x, optWG natW r) :: Γ) [] D) rest s (k r) R) :
    SpecR (Inv C s Γ M D) (ocGetP (C.mg (.n .od)) x (vv xh) rest) s (odGet h >>= k) R := by
  have run : (odGet h >>= k) s = k (memoSelN .od s.memos)[h]? s := rfl
  refine specR_congr run ?_
  unfold ocGetP
  refine specR_assignI x (ocOffE (vv xh)) _ hx (sev_ocOffE Γ _ h (by simp [sev, vv, gh])) ?_
  intro t0 ht0
  have hlt : ∀ n, (memoSelN .od s.memos)[h]? = some n → n < 2 ^ 63 := by
    obtain ⟨_, _, _, G, _, _, _, hent⟩ : OCacheAt t0 (C.mg (.n .od)) (memoSelN .od s.memos) := ht0.sr.memoN .od
    exact fun n hn => (hent h n hn).1
  refine specR_pre_assign x _ (fun _ => optWG natW (memoSelN .od s.memos)[h]?) (fun t ht => ?_)
    (fun t ht => ht.decl x hx) (fun t ht => inv_set ht x _)
    (specR_mono (hk _ hlt) (fun t ht => inv_shadow x _ _ ht) (fun _ _ _ _ h => h)) t0 ht0
  have hc : OCacheAt t (C.mg (.n .od)) (memoSelN .od s.memos) := ht.sr.memoN .od
  exact ocGet_val t _ _ hc x (vv xh) h (ht.env x _ (by simp [Env.get]))
    (ev_vv t xh _ (ht.env xh _ (by simp [Env.get, hxh, gh])))

/-- The twin's `odSet`, as the cache's set. -/
theorem specR_ocSetI {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x xh xv : MlS) (hxh : xh ≠ x) (hxv : xv ≠ x) (h : EIdx) (r : Nat) (hr : r < 2 ^ 63) (hx : x ∈ D)
    (gh : Γ.get xh = some (Enc.idxW h)) (gv : Γ.get xv = some (natW r))
    (hk : SpecR (Inv C { s with memos := memoUpdN .od s.memos (odCacheIns (memoSelN .od s.memos) h r) }
      ((x, BitVec.ofNat 64 (16 * ocSlot h)) :: Γ) [] D) rest
      { s with memos := memoUpdN .od s.memos (odCacheIns (memoSelN .od s.memos) h r) } (k ())
      R) :
    SpecR (Inv C s Γ M D) (ocSetP (C.mg (.n .od)) x (vv xh) (vv xv) rest) s (odSet h r >>= k) R := by
  unfold ocSetP
  refine specR_assignI x _ _ hx (sev_ocOffE Γ _ h (by simp [sev, vv, gh])) ?_
  refine specR_bind (Q1 := fun _ s'' t =>
      s'' = { s with memos := memoUpdN .od s.memos (odCacheIns (memoSelN .od s.memos) h r) } ∧
      Inv C { s with memos := memoUpdN .od s.memos (odCacheIns (memoSelN .od s.memos) h r) }
        ((x, BitVec.ofNat 64 (16 * ocSlot h)) :: Γ) [] D t) ?_ (fun a s'' => ?_)
  · intro t ht
    have hc : OCacheAt t (C.mg (.n .od)) (memoSelN .od s.memos) := ht.sr.memoN .od
    obtain ⟨u, he, hloc, hglob, hcode, hdom, hout, hc'⟩ := ocSet_eval t _ _ hc x xh xv h r hr
      (ht.env x _ (by simp [Env.get])) (ht.env xh _ (by simp [Env.get, hxh, gh]))
      (ht.env xv _ (by simp [Env.get, hxv, gv]))
    right
    rw [he]
    refine ⟨rfl, (), _, rfl, rfl, sr_ocache hok ht.sr _ hout hdom hglob hcode hc', fun y w hy => ?_,
      fun _ _ hm => absurd hm (by simp), fun y hy => ?_⟩
    · show u.locals.lookup y = _; rw [hloc]; exact ht.env y w hy
    · show ∃ w, u.locals.lookup y = _; rw [hloc]; exact ht.decl y hy
  · intro t ⟨e, ht⟩; subst e; cases a; exact hk t ht

end ConPanqueque.T
