import ConPanqueque.NM.L2.CvArm

/-!
# NM/L2/Bound: the step of the driver between two runs of `nm_check` (retention across records)

`nm_check` begins with `nm_boundary` (`10_store.pk`), which resets the region only when it is
large; otherwise the values, the frames and every table of the engine are KEPT, while the front
end has added nodes and atoms and the driver has installed constants (the constant table and the
literal cells changed, the environment grew).

* `setCt`, `Inv.setCt`, `TRelN.setCt`: nothing of the invariant or of the table relation but
  `CtOK` reads the constant table or the literal cells.
* `EnvLe`: the environment grew (a stored constant stays what it is); `deltaBody`, `deltaStep`
  are stable under it.
* `TRelN`: the table relation without `CtOK` (what survives a change of the constant table).
* `Bnd s s'`: **the step from the state `s` a record left to the state `s'` the next run of
  `nm_check` starts from**: `reset` (`region_reset`: empty caches, any stores with `Inv`; the
  atom stores are unrelated to the old ones, so bignum ids may be reused: `bg_trim`), or `keep`
  (atoms and nodes grew, values, frames and caches are the same, the stores are well formed and
  hash-consed).
* **`Bnd.rel`**: after a boundary, at an environment that grew and whose constant table the
  state holds (`CtOK`), the state satisfies `Inv` and its tables are those of an L1 state with
  the same clock whose tables are among the old ones (`St.Sub`: what `nmCoreS.Run` admits).
-/

namespace NM.L2
open ConLeche ConLeche.Rules

/-! ## A change of the constant table and the literal cells -/

/-- The state with another constant table and other literal cells. -/
def setCt (ct : CTab) (cfg : LitCfg) (s : State) : State := { s with ct := ct, cfg := cfg }

theorem absV_setCt (ct : CTab) (cfg : LitCfg) (s : State) :
    ∀ v, absV (setCt ct cfg s) v = absV s v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    have hfn : (fun x => if _h : x < v then absV (setCt ct cfg s) x else Val.dummy) =
        fun x => if _h : x < v then absV s x else Val.dummy := by
      funext x
      split
      · exact ih x ‹_›
      · rfl
    rw [absV, absV]
    show (match s.vals[v]? with
      | none => Val.dummy
      | some r => absRow s.atoms s.nodes s.frames
          (fun x => if _h : x < v then absV (setCt ct cfg s) x else Val.dummy) r) = _
    rw [hfn]
    rfl

theorem absP_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absP (setCt ct cfg s) = absP s := by
  funext p; unfold absP; rw [absV_setCt, absV_setCt]

theorem absOrg_setCt (ct : CTab) (cfg : LitCfg) (s : State) :
    absOrg (setCt ct cfg s) = absOrg s := by
  unfold absOrg
  refine List.map_congr_left fun p _ => ?_
  have hF : absF (setCt ct cfg s) p.2.1 = absF s p.2.1 := by
    unfold absF
    rw [show absV (setCt ct cfg s) = absV s from funext (absV_setCt ct cfg s)]
    rfl
  show (absV (setCt ct cfg s) p.1, absN s.atoms s.nodes p.2.2, (absF (setCt ct cfg s) p.2.1).inst,
    (absF (setCt ct cfg s) p.2.1).slots) = _
  rw [absV_setCt, hF]
  rfl

theorem absF_setCt (ct : CTab) (cfg : LitCfg) (s : State) (x : Nat) :
    absF (setCt ct cfg s) x = absF s x := by
  unfold absF
  rw [show absV (setCt ct cfg s) = absV s from funext (absV_setCt ct cfg s)]
  rfl

/-- Coverage does not read the constant table. -/
theorem RCov.setCt {s : State} (h : RCov s) (_hwf : s.WF) (ct : CTab) (cfg : LitCfg) :
    RCov (L2.setCt ct cfg s) :=
  fun id r hr => by
    have h0 : RowCov s r := h id r hr
    cases r <;> first
      | trivial
      | (show Covers _ (absF (L2.setCt ct cfg s) _).slots; rw [absF_setCt]; exact h0)

theorem absKey_setCt (ct : CTab) (cfg : LitCfg) (s : State) (k : TKey) :
    absKey (L2.setCt ct cfg s) k = absKey s k := by
  cases k with
  | val v => exact absV_setCt ct cfg s v
  | node n x => show nodeVal _ (absF (setCt ct cfg s) x) = _; rw [absF_setCt]; rfl

theorem absT_setCt (ct : CTab) (cfg : LitCfg) (s : State) (T : T2) :
    absT (setCt ct cfg s) T = absT s T := by
  cases T with
  | val v => show TVal.val (absV (setCt ct cfg s) v) = _; rw [absV_setCt]; rfl
  | lamTy n x => show lamTyOf _ (absF (setCt ct cfg s) x) = _; rw [absF_setCt]; rfl

theorem absPend_setCt (ct : CTab) (cfg : LitCfg) (s : State) (p : Pend2) :
    absPend (setCt ct cfg s) p = absPend s p := by
  cases p with
  | none => rfl
  | some q =>
    show some ((absF (setCt ct cfg s) q.2.1).slots,
      q.2.2.map fun p => (p.1, absV (setCt ct cfg s) p.2)) = _
    rw [absF_setCt, show absV (setCt ct cfg s) = absV s from funext (absV_setCt ct cfg s)]
    rfl

theorem absIo_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absIo (setCt ct cfg s) = absIo s := by
  funext p; unfold absIo; rw [absKey_setCt, absV_setCt]

theorem absTf_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absTf (setCt ct cfg s) = absTf s := by
  funext p; unfold absTf absTP; rw [absKey_setCt, absT_setCt, absPend_setCt]

theorem absCk_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absCk (setCt ct cfg s) = absCk s := by
  funext p; unfold absCk absCkK; rw [absKey_setCt, absV_setCt]

theorem KOK.setCt {s : State} {k : TKey} (h : KOK s k) (ct : CTab) (cfg : LitCfg) :
    KOK (L2.setCt ct cfg s) k := by
  cases k <;> exact h

theorem TOK.setCt {s : State} {T : T2} (h : TOK s T) (ct : CTab) (cfg : LitCfg) :
    TOK (L2.setCt ct cfg s) T := by
  cases T with
  | val v => exact h
  | lamTy n x =>
    refine ⟨h.1, h.2.1, ?_⟩
    show Covers _ (absF (L2.setCt ct cfg s) x).slots
    rw [absF_setCt]
    exact h.2.2

theorem POK.setCt {s : State} {p : Pend2} (h : POK s p) (ct : CTab) (cfg : LitCfg) :
    POK (L2.setCt ct cfg s) p := by
  cases p with
  | none => trivial
  | some q => exact ⟨TOK.setCt h.1 ct cfg, h.2⟩

theorem PT.setCt {s : State} {T : T2} {p : Pend2} (h : PT s T p) (ct : CTab) (cfg : LitCfg) :
    PT (L2.setCt ct cfg s) T p := by
  cases T with
  | val v => cases p <;> trivial
  | lamTy n x =>
    cases p with
    | none => trivial
    | some q =>
      obtain ⟨n0, f0, σ⟩ := q
      refine ⟨h.1, ?_⟩
      rw [absF_setCt, absF_setCt]
      exact h.2

theorem absPr_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absPr (setCt ct cfg s) = absPr s := by
  funext p; unfold absPr; rw [absV_setCt, absV_setCt, funext (absV_setCt ct cfg s)]

theorem absSp_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absSp (setCt ct cfg s) = absSp s := by
  funext p; unfold absSp; rw [absV_setCt, absV_setCt]

theorem absPf_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absPf (setCt ct cfg s) = absPf s := by
  funext p; unfold absPf; rw [absV_setCt]

theorem absGd_setCt (ct : CTab) (cfg : LitCfg) (s : State) : absGd (setCt ct cfg s) = absGd s := by
  funext p; unfold absGd; rw [absV_setCt]


theorem State.WF.setCt {s : State} (h : s.WF) (ct : CTab) (cfg : LitCfg) :
    (L2.setCt ct cfg s).WF :=
  ⟨h.atoms, h.nodes, h.v0, fun id r hr => by
    have h0 : RowOK s id r := h.rows id r hr
    cases r <;> exact h0, h.frames, h.vnodup, h.fnodup, h.fcanon⟩

theorem State.COK.setCt {s : State} (h : s.COK) (ct : CTab) (cfg : LitCfg) :
    (L2.setCt ct cfg s).COK := by
  have hV : absV (L2.setCt ct cfg s) = absV s := funext (absV_setCt ct cfg s)
  have hF : absF (L2.setCt ct cfg s) = absF s := funext (absF_setCt ct cfg s)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => h.evS p hp, fun p hp => ?_, h.orgE⟩
  rotate_right
  · have h0 := h.dom p hp
    unfold DomRow at h0 ⊢
    rw [hV, hF]; exact h0
  rotate_right
  · have h0 := h.orgT p hp
    unfold OrgT at h0 ⊢
    rw [hF]; exact h0
  · have h0 := h.ev p hp
    unfold EvRow at h0 ⊢
    rw [hV, hF]; exact h0
  · have h0 := h.lc p hp
    unfold LeafRow at h0 ⊢
    rw [hV]; exact h0
  · have h0 := h.cval p hp
    unfold CvRow at h0 ⊢
    rw [hV]; exact h0
  · have h0 := h.org p hp
    unfold EvRow at h0 ⊢
    rw [hV, hF]; exact h0

theorem TyInv.setCt {s : State} (h : TyInv s) (ct : CTab) (cfg : LitCfg) :
    TyInv (L2.setCt ct cfg s) :=
  ⟨fun p hp => ⟨(h.tyio p hp).1.setCt ct cfg, (h.tyio p hp).2⟩,
    fun p hp =>
      have h0 := h.tyf p hp
      ⟨h0.1.setCt ct cfg, h0.2.1.setCt ct cfg, h0.2.2.1.setCt ct cfg, h0.2.2.2.setCt ct cfg⟩,
    fun p hp => ⟨(h.chk p hp).1.setCt ct cfg, (h.chk p hp).2⟩,
    ⟨h.cv.pos, h.cv.neg, h.cv.sip, h.cv.prf, h.cv.guard⟩⟩

/-- **The invariant does not read the constant table.** -/
theorem Inv.setCt {s : State} (h : Inv s) (ct : CTab) (cfg : LitCfg) : Inv (L2.setCt ct cfg s) :=
  ⟨h.wf.setCt ct cfg, h.cok.setCt ct cfg, h.inj, h.wcc, h.w, h.red, h.unf, h.ty.setCt ct cfg,
    h.cov.setCt h.wf ct cfg, h.fixC, h.fixW⟩

/-! ## The table relation without the constant table -/

/-- **`TRel` without `CtOK`**: what of the table relation survives a change of the constant
table. -/
structure TRelN (env : Env) (s : State) (t : St) : Prop where
  wcc : t.wcc = s.c.t.wcc.map (absP s)
  w : t.w = s.c.t.w.map (absP s)
  red : t.red = s.c.t.red.map (absP s)
  org : t.org = absOrg s
  burn : t.burn = s.c.t.burn
  dred : ∀ p ∈ s.c.t.red, (deltaStep env (absV s p.1)).isSome = true
  unf : ∀ p ∈ s.c.t.unf, ∃ c us, absV s p.1 = .const c us ∧
    deltaBody env c us = some (absV s p.2)
  ty : TyRel s t

theorem TRel.toN {env : Env} {s : State} {t : St} (h : TRel env s t) : TRelN env s t :=
  ⟨h.wcc, h.w, h.red, h.org, h.burn, h.dred, h.unf, h.ty⟩

theorem TRelN.rel {env : Env} {s : State} {t : St} (h : TRelN env s t) (hct : CtOK env s) :
    TRel env s t :=
  ⟨h.wcc, h.w, h.red, h.org, h.burn, h.dred, h.unf, hct, h.ty⟩

/-- A state with empty caches is related to the empty L1 tables, at any clock. -/
theorem TRelN.fresh {env : Env} {s : State} (hc : s.c = {}) (c : Nat) :
    TRelN env s { clk := c } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, rfl, ?_, ?_⟩⟩⟩ <;>
    simp [hc, absOrg]

theorem TRelN.grow {env : Env} {s s' : State} {t : St} (hI : Inv s) (h : TRelN env s t)
    (hle : s.Le s') (ht : s'.c.t = s.c.t) (ho : s'.c.org = s.c.org) : TRelN env s' t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.ty.grow hI.wf hI.ty hle ht⟩
  · rw [ht, absP_le hI.wf hle hI.wcc]; exact h.wcc
  · rw [ht, absP_le hI.wf hle hI.w]; exact h.w
  · rw [ht, absP_le hI.wf hle hI.red]; exact h.red
  · rw [absOrg_le hI.wf hI.cok hle ho]; exact h.org
  · rw [ht]; exact h.burn
  · rw [ht]
    intro p hp
    rw [absV_le' hI.wf hle (hI.red p hp).1.2]
    exact h.dred p hp
  · rw [ht]
    intro p hp
    rw [absV_le' hI.wf hle (hI.unf p hp).1.2, absV_le' hI.wf hle (hI.unf p hp).2.2]
    exact h.unf p hp

theorem TRelN.setCt {env : Env} {s : State} {t : St} (h : TRelN env s t) (ct : CTab)
    (cfg : LitCfg) : TRelN env (L2.setCt ct cfg s) t := by
  have hV : absV (L2.setCt ct cfg s) = absV s := funext (absV_setCt ct cfg s)
  refine ⟨?_, ?_, ?_, ?_, h.burn, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, h.ty.cv.sipOn, ?_, ?_⟩⟩⟩
  · rw [absP_setCt]; exact h.wcc
  · rw [absP_setCt]; exact h.w
  · rw [absP_setCt]; exact h.red
  · rw [absOrg_setCt]; exact h.org
  · rw [hV]; exact h.dred
  · rw [hV]; exact h.unf
  · rw [absIo_setCt]; exact h.ty.tyio
  · rw [absTf_setCt]; exact h.ty.tyf
  · rw [absCk_setCt]; exact h.ty.chk
  · rw [absPr_setCt]; exact h.ty.cv.pos
  · rw [absPr_setCt]; exact h.ty.cv.neg
  · rw [absSp_setCt]; exact h.ty.cv.sip
  · rw [absPf_setCt]; exact h.ty.cv.prf
  · rw [absGd_setCt]; exact h.ty.cv.guard

/-! ## Growth of the environment -/

/-- **The environment grew**: a stored constant is still the same constant. -/
def EnvLe (env env' : Env) : Prop := ∀ n ci, env.find? n = some ci → env'.find? n = some ci

theorem EnvLe.refl (env : Env) : EnvLe env env := fun _ _ h => h

theorem EnvLe.trans {a b c : Env} (h1 : EnvLe a b) (h2 : EnvLe b c) : EnvLe a c :=
  fun n ci h => h2 n ci (h1 n ci h)

theorem EnvLe.push {env : Env} {L : List ConstantInfo} {Q : List ProjTable}
    (hfr : ∀ c ∈ L, env.find? c.name = none) : EnvLe env (env.pushDelta L Q) :=
  fun _ _ h => ConLeche.Model.find?_pushDelta_of_fresh hfr h

theorem deltaBody_envLe {env env' : Env} (h : EnvLe env env') {c : Name} {us : List Level}
    {b : Val} (hb : deltaBody env c us = some b) : deltaBody env' c us = some b := by
  unfold deltaBody at hb ⊢
  split at hb
  · rename_i cv value hint hf
    rw [h _ _ hf]
    exact hb
  · exact nomatch hb

theorem deltaStep_envLe {env env' : Env} (h : EnvLe env env') {v : Val}
    (hv : (deltaStep env v).isSome = true) : (deltaStep env' v).isSome = true := by
  unfold deltaStep at hv ⊢
  split at hv
  · rename_i c us args hh
    rw [Option.isSome_map] at hv ⊢
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
    rw [deltaBody_envLe h hb]
    rfl
  · exact nomatch hv

theorem TRelN.envLe {env env' : Env} {s : State} {t : St} (h : TRelN env s t)
    (he : EnvLe env env') : TRelN env' s t :=
  ⟨h.wcc, h.w, h.red, h.org, h.burn, fun p hp => deltaStep_envLe he (h.dred p hp),
    fun p hp =>
      let ⟨c, us, h1, h2⟩ := h.unf p hp
      ⟨c, us, h1, deltaBody_envLe he h2⟩, h.ty⟩

/-! ## The boundary -/

/-- **The step of the driver between the end of one run of `nm_check` and the start of the
next** (`nm_boundary`, and everything the front end and the driver did in between).
`reset`: `region_reset`; the new state has empty caches and is otherwise unrelated to the old
one (in particular its atom stores: literal ids may name other numbers, `bg_trim`).
`keep`: no reset; the atom stores and the node store grew (`Atoms.Ext`: an id in use keeps its
denotation), the value rows, the frames and every table are the same, the constant table and
the literal cells are free. -/
inductive Bnd (s s' : State) : Prop
  | reset : Inv s' → s'.c = {} → Bnd s s'
  | keep : s.atoms.Ext s'.atoms →
      (∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → s'.nodes[n]? = some e) →
      s'.vals = s.vals → s'.frames = s.frames → s'.c = s.c → s'.WF → s'.atoms.Inj → Bnd s s'

/-- **What the driver's loop carries from record to record**: the state satisfies the
invariant and its tables are those of the L1 state `t`, at an environment that the current one
extends. -/
def Carry (env : Env) (s : State) (t : St) : Prop :=
  Inv s ∧ ∃ env₀, EnvLe env₀ env ∧ TRelN env₀ s t

theorem Carry.envLe {env env' : Env} {s : State} {t : St} (h : Carry env s t)
    (he : EnvLe env env') : Carry env' s t :=
  ⟨h.1, h.2.elim fun e0 h0 => ⟨e0, h0.1.trans he, h0.2⟩⟩

/-- **After a boundary** the state satisfies the invariant and its tables are those of an L1
state with the same clock whose tables are among the old ones. -/
theorem Bnd.rel {env : Env} {s s' : State} {t : St} (hb : Bnd s s') (hC : Carry env s t) :
    Inv s' ∧ ∃ t₀ : St, t₀.Sub t ∧ t₀.clk = t.clk ∧ TRelN env s' t₀ := by
  cases hb with
  | reset hI hc =>
    refine ⟨hI, { clk := t.clk }, ?_, rfl, TRelN.fresh hc _⟩
    constructor <;> intro p hp <;> cases hp
  | keep ha hn hv hf hc hwf hinj =>
    obtain ⟨hI, env₀, he, hT⟩ := hC
    have hle : s.Le (setCt s.ct s.cfg s') :=
      ⟨ha, hn, fun i r h => by show s'.vals[i]? = some r; rw [hv]; exact h,
        fun i r h => by show s'.frames[i]? = some r; rw [hf]; exact h, rfl, rfl,
        fun k r h => by show assoc k s'.c.t.wcc = some r; rw [hc]; exact h,
        fun k r h => by show assoc k s'.c.t.w = some r; rw [hc]; exact h⟩
    have hc1 : (setCt s.ct s.cfg s').c = s.c := hc
    have hwf1 := hwf.setCt s.ct s.cfg
    have hI1 : Inv (setCt s.ct s.cfg s') :=
      hI.grow hle hwf1 (hI.cok.mono hI.wf hle hc1) hinj (by rw [hc1])
        (hI.cov.plain hI.wf hle (Plain.of_vals hv))
    have hT1 := (hT.grow hI hle (by rw [hc1]) (by rw [hc1])).envLe he
    exact ⟨hI1.setCt s'.ct s'.cfg, t, St.Sub.refl t, rfl, hT1.setCt s'.ct s'.cfg⟩

end NM.L2

#print axioms NM.L2.Bnd.rel
