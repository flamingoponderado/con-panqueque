import ConPanqueque.Lift.Trial.ValLoop
import ConPanqueque.Lift.Trial.ValOrg

/-!
# Trial: `infer_val_full_x`

**`infer_valX_wp`**: `infer_val_full_x` is the model's `inferP2` (`ivFM`: a closure is typed at its node, any other value by `valP2` with the spine walk `appV2`), and the origin of the
type is where the program looks for it (`SubjP`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_toNat pair_hi pair_lo)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps LvlCmp State FRec NRec K VOK VRec T2 Pend2 TKey setT nodeRow orgOf2 vdOf fvdOf rowD memoF2 getTyf2 putTyf2 noOg2 valP2 appV2 valArg walkP2 dropN2 whnf2 projType2 guard2 inferAtom2)

variable {σ : Type}

/-- The end of a spine: the origin is stored, or the pairs are dropped. -/
noncomputable def ivEnd (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0)) fun v =>
    PM.popS List.tail
      ((if v = 0 then PM.pure (SR.norm (0 :: x))
          else
            PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0))
              fun y =>
              if y = x.getD 6 0 then PM.pure (SR.norm (1 :: x))
              else PM.pure (SR.norm (0 :: x))).seqS
        fun x =>
        (if x.getD 0 0 = 0 then
              PM.upd
                (fun x_1 => st64 C x_1 68719477848 (x.getD 3 0))
                (PM.pure (SR.norm x))
            else
              (Nm.l_og_store C
                    (x.getD 9 0 <<< (32 : Nat) ||| 4294967295)
                    (x.getD 4 0) (x.getD 3 0)).call
                (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS
          fun x =>
          PM.upd
            (fun x_1 => st64 C x_1 68719477760 (x.getD 4 0))
            (PM.pure (SR.norm x)))

/-! ### The model's side -/

/-- `infer_val_full_x`'s model. -/
noncomputable def ivFM (slot : Nat → Nat → Nat) (cmp : LvlCmp) (Wh Iv : Nat × Nat → Nat → K Nat) (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool)
    (v : Nat) (k : Nat × Nat) : K (T2 × Pend2) :=
  K.read (fun s => rowD s v) >>= fun r =>
    match r with
    | .thunk a f => InN k a f
    | .lam a f => InN k a f
    | .pi a f => InN k a f
    | _ => valP2 (lvlOps slot) (lvlInst slot) lvlLo cmp k.1 (appV2 (lvlOps slot) k.1 (Wh k) (InP k) (InN k) (Ck k)) (Wh k) (InP k) (Iv k) v

section
variable {slot : Nat → Nat → Nat} {cmp : LvlCmp} {Wh Iv : Nat × Nat → Nat → K Nat} {InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Ck : Nat × Nat → T2 → Nat → K Bool}
  {fs fs1 fs2 fs3 fs' : State} {v : Nat}

theorem runs_ivf_clos {r : VRec} {n f0 : Nat} {q : T2 × Pend2} (hr : rowD fs v = r) (hc : closOf r = some (n, f0)) (h : Runs (fun i => InN i n f0) fs q fs') : Runs (ivFM slot cmp Wh Iv InN InP Ck v) fs q fs' := by
  unfold ivFM; refine runs_rd ?_; rw [hr]
  cases r <;> cases hc <;> exact h

theorem runs_ivf_val {r : VRec} {q : T2 × Pend2} (hr : rowD fs v = r) (hc : r.isClos = false)
    (h : Runs (fun k => valP2 (lvlOps slot) (lvlInst slot) lvlLo cmp k.1 (appV2 (lvlOps slot) k.1 (Wh k) (InP k) (InN k) (Ck k)) (Wh k) (InP k) (Iv k) v) fs q fs') : Runs (ivFM slot cmp Wh Iv InN InP Ck v) fs q fs' := by
  unfold ivFM; refine runs_rd ?_; rw [hr]
  cases r <;> first | exact h | cases hc

/-- What the memo of a value is in front of. -/
noncomputable def ivSt (slot : Nat → Nat → Nat) (cmp : LvlCmp) (Wh Iv : Nat × Nat → Nat → K Nat) (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool)
    (v : Nat) (r : VRec) (k : Nat × Nat) : K (T2 × Pend2) :=
  match r with
  | .app _ _ => K.read (fun s => orgOf2 s v) >>= fun o =>
      match o with
      | some (f, n) => InN k n f
      | none =>
        K.read (fun s => rowD s v) >>= fun r =>
          match r with
          | .app h args => InP k h >>= fun Th => walkP2 (lvlOps slot) k.1 (Wh k) (dropN2 (InN k)) (Ck k) Th.1 Th.2 (args.map (valArg (InP k)))
          | _ => K.fail .internal
  | .proj sn i subj => noOg2 ((InP k subj >>= fun p => pure p.1) >>= fun T =>
      match T with
      | .val tp => projType2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (Wh k) (Iv k)) (Wh k) (fun t => pure (.val t)) sn i tp subj
      | .lamTy _ _ => K.fail .internal)
  | r => inferAtom2 (lvlOps slot) (lvlInst slot) lvlLo k.1 r >>= fun t => pure (.val t, none)

theorem runs_ivf_memo {r : VRec} {q : T2 × Pend2} (hr : rowD fs v = r) (hc : r.isClos = false) (hz : r ≠ .none)
    (h : Runs (fun k => memoF2 (getTyf2 (.val v)) (putTyf2 (.val v)) (ivSt slot cmp Wh Iv InN InP Ck v r k)) fs q fs') : Runs (ivFM slot cmp Wh Iv InN InP Ck v) fs q fs' := by
  refine runs_ivf_val hr hc ?_
  unfold valP2; refine runs_rd ?_; rw [hr]
  cases r <;> first | exact h | exact absurd rfl hz | cases hc

theorem runs_ivs_org {hd : Nat} {as : List Nat} {f n : Nat} {q : T2 × Pend2} (ho : orgOf2 fs v = some (f, n)) (h : Runs (fun k => InN k n f) fs q fs') : Runs (ivSt slot cmp Wh Iv InN InP Ck v (.app hd as)) fs q fs' := by
  unfold ivSt; refine runs_rd ?_; rw [ho]; exact h

theorem runs_ivs_app {hd : Nat} {as : List Nat} {q q' : T2 × Pend2} (hr : rowD fs v = .app hd as) (ho : orgOf2 fs v = none) (h : Runs (fun k => InP k hd) fs q fs1)
    (h' : Runs (vkM (lvlOps slot) Wh (fun k => dropN2 (InN k)) InP Ck as q.1 q.2) fs1 q' fs') : Runs (ivSt slot cmp Wh Iv InN InP Ck v (.app hd as)) fs q' fs' := by
  unfold ivSt; refine runs_rd ?_; rw [ho]; dsimp only; refine runs_rd ?_; rw [hr]
  exact h.bind (g := fun k Th => walkP2 (lvlOps slot) k.1 (Wh k) (dropN2 (InN k)) (Ck k) Th.1 Th.2 (as.map (valArg (InP k)))) (h'.eq fun _ => rfl)

theorem runs_ivs_proj {sn i subj tp r : Nat} {p : Pend2} (h : Runs (fun k => InP k subj) fs (.val tp, p) fs1)
    (h' : Runs (fun k => projType2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (Wh k) (Iv k)) (Wh k) pure sn i tp subj) fs1 r fs') : Runs (ivSt slot cmp Wh Iv InN InP Ck v (.proj sn i subj)) fs (.val r, none) fs' := by
  unfold ivSt noOg2
  refine Runs.bind (a := T2.val r) (fs1 := fs') ?_ (Runs.pure _ _)
  refine Runs.bind (a := T2.val tp) (fs1 := fs1) (h.bind (g := fun _ p => pure p.1) (Runs.pure _ _)) ?_
  exact (h'.bind (g := fun _ t => pure (T2.val t)) (Runs.pure _ _)).eq fun k => by dsimp only; rw [projType2_fin (fin2 := fun t => pure (T2.val t))]

theorem runs_ivs_atom {r : VRec} {t : Nat} (hk : 1 ≤ r.kind ∧ r.kind ≤ 4) (h : Runs (fun k => inferAtom2 (lvlOps slot) (lvlInst slot) lvlLo k.1 r) fs t fs') : Runs (ivSt slot cmp Wh Iv InN InP Ck v r) fs (.val t, none) fs' := by
  have q := h.bind (g := fun _ t => pure (T2.val t, (none : Pend2))) (Runs.pure _ _)
  unfold ivSt
  cases r <;> first | exact q | (exfalso; simp [VRec.kind] at hk)
end

/-! ### The machine's side -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Tf : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Th : W → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty7 : Gh} {b b1 : W} {m : W → W} {φ : HolFfiState σ} {s s7 : St σ} {I I7 : IdMap} {fs fs7 : State} {c c7 : Lsp} {N : Nat} {Cv : Nat × Nat → Nat → Nat → K Bool} {InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {InP : Nat × Nat → Nat → K (T2 × Pend2)}
  {Ck : Nat × Nat → T2 → Nat → K Bool} {Wh Iv : Nat × Nat → Nat → K Nat} {Sx : Nat → NM.L2.Steps} {cmp : LvlCmp} {Lp : Nat → Nat} {Rl : Nat → W}

/-- **The end of a spine.** -/
theorem ivEnd_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C Tf) (hF : ∀ e, LspFree (Tf e)) (hN : s7.clock ≤ N) (hb : TopOK b) (ho : OgOK b b1) (hls : LspS c m) (hle : c.Le c7)
    (hm : EMid (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c7) nn ty b b1 m φ I fs ty7 s7 I7 fs7) {v hd : Nat} {as : List Nat} (hv : VOK fs7 v) (hr : fs7.vals[v]? = some (.app hd as)) {t : T2} {p : Pend2} (htt : TyR I7 fs7 t)
    (hO : OgAt C s7.mem I7 fs7 c7.n b t p) {cnt i o tg : W} :
    wp (ivEnd C (vkL cnt i (nw c.n) b o (tyW I7 t) tg (I7.V v))) (normQ fun vs s' => vs = vkL cnt i (nw c.n) b o (tyW I7 t) tg (I7.V v) ∧ s'.clock ≤ N ∧ ∃ e ty8, PendE fs7 (.val v) (t, p) e ∧ EntOK I7 fs7 (.val v, (t, p)) ∧
      EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b m φ I fs ty8 s' I7 fs7) X s7 := by
  have hp7 := hm.pre
  have hA : AppK fs7 (.val v) := ⟨hd, as, hr⟩
  have hK : FkOK fs7 (.val v) := ⟨hv, fun r e => by rw [hr] at e; cases e; rfl⟩
  have hent : EntOK I7 fs7 (.val v, (t, p)) := ⟨hK, htt, by
    cases p with
    | none => trivial
    | some q => obtain ⟨f', _, h1, -, h3, -, -, -, -, -, h9, -⟩ := hO; exact ⟨⟨f', h1⟩, h3, h9, hA⟩⟩
  unfold ivEnd
  refine (?_ : wp (PM.ev (fun x_1 => ld32 C x_1.mem b) _) _ X s7)
  have key : ∀ kp : W, ((kp = 0 ∧ p = none) ∨ (kp = 1 ∧ ∃ q, p = some q)) → wp ((fun x : List W => (if x.getD 0 0 = 0 then PM.upd (fun x_1 => st64 C x_1 68719477848 (x.getD 3 0)) (PM.pure (SR.norm x))
        else (Nm.l_og_store C (x.getD 9 0 <<< (32 : Nat) ||| 4294967295) (x.getD 4 0) (x.getD 3 0)).call (fun x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
          PM.upd (fun x_1 => st64 C x_1 68719477760 (x.getD 4 0)) (PM.pure (SR.norm x))) (kp :: vkL cnt i (nw c.n) b o (tyW I7 t) tg (I7.V v)))
      (popQ List.tail (normQ fun vs s' => vs = vkL cnt i (nw c.n) b o (tyW I7 t) tg (I7.V v) ∧ s'.clock ≤ N ∧ ∃ e ty8, PendE fs7 (.val v) (t, p) e ∧ EntOK I7 fs7 (.val v, (t, p)) ∧
        EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b m φ I fs ty8 s' I7 fs7)) X s7 := by
    intro kp hkp
    refine wp_seqM (fun vs s8 => vs = kp :: vkL cnt i (nw c.n) b o (tyW I7 t) tg (I7.V v) ∧ s8.clock ≤ N ∧ ∃ e ty8, PendE fs7 (.val v) (t, p) e ∧
      EMid (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b b1 m φ I fs ty8 s8 I7 fs7) ?_ ?_
    · rcases hkp with ⟨rfl, rfl⟩ | ⟨rfl, q, rfl⟩
      · refine wp_ite (fun _ => ?_) fun e => absurd rfl e
        have hls' : LspS c (upd1 s7.mem LSPN (nw c.n)) := ⟨upd1_self _ _ _, hls.lt, fun q h1 h2 => by
          have hlt := hls.lt
          have eN : LSPN.toNat = 68719477848 := rfl
          rw [upd1_ne _ _ (ne_of_toNat (by omega)), hp7.tab.2.prs q h1 (by have := hle.1; omega)]; exact hle.2 q h1 h2⟩
        have st := hp7.lsp (s' := { s7 with mem := upd1 s7.mem LSPN (nw c.n) }) hV (hF []) (SameF.refl _) (fun q hq => upd1_ne _ _ fun e => hq (.inr e)) hls'
        exact wp_upd (m := upd1 s7.mem LSPN (nw c.n)) (by show st64 C s7.mem LSPN _ = _; rw [st64_upd1, ite_eq_left (lspn_dom hD)]; rfl) (wp_pure ⟨rfl, hN, [], ty7, PendE.none', hm.step' st⟩)
      · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => ?_
        refine wp_callC (N := N) hN (Q' := fun _ s' => ∃ e, ((NM.assoc (.val v) fs7.c.t.tyf = none ∧ e = [((.val v : TKey), (t, some q))]) ∨ ((∃ q, NM.assoc (.val v) fs7.c.t.tyf = some q) ∧ e = [])) ∧
            EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty7 b1 s7.mem s7.ffi I7 fs7 ty7 s' I7 fs7) (fun _ => ?_) ?_
        · show wp (Nm.l_og_store C (fkW I7 (.val v)) b (nw c.n)) _ _ _
          exact og_store_wp (s := s7.dec) hV hT hF hp7.dec hle hK hA hO ho
        rintro _ s9 hc9 ⟨e, x1, x2⟩
        exact wp_pure ⟨rfl, hc9, e, ty7, x1.imp (fun x => ⟨x.1, .inl x.2⟩) id, hm.step' x2⟩
    rintro _ s8 ⟨rfl, hc8, e, ty8, hpe, st8⟩
    exact wp_upd (m := upd1 s8.mem GSS b) (by show st64 C s8.mem GSS b = _; rw [st64_upd1, ite_eq_left st8.pre.ss.2]) (wp_pure ⟨rfl, hc8, e, ty8, hpe, hent, st8.pop hV hb⟩)
  cases p with
  | none => exact wp_ev (a := 0) (by exact hO) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (key 0 (.inl ⟨rfl, rfl⟩))) fun e => absurd rfl e)))
  | some q =>
    obtain ⟨f', off, x1, -, x3, x4, -⟩ := id hO
    have hne : tyW I7 t ≠ 0 := by subst x1; exact htt.1
    exact wp_ev (a := tyW I7 t) (by exact x4) (wp_popS (wp_seqS (wp_ite (fun e => absurd e hne) fun _ => wp_ev (a := tyW I7 t) (by exact x4) (wp_ite (fun _ => wp_pure (key 1 (.inr ⟨rfl, q, rfl⟩))) fun e => absurd rfl e))))

/-- A node's type that is there already is what `InN` gives. -/
def HitN (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) : Prop := ∀ (fs : State) (n f0 f : Nat) (r : NRec) (p : T2 × Pend2), fs.WF → nodeRow fs n = some r → StepRow r → TrimAt fs n f0 f → NM.assoc (.node n f) fs.c.t.tyf = some p →
  Runs (fun i => InN i n f0) fs p fs

/-- The node of a closure row. -/
theorem closNode (hwf : fs.WF) {v n f0 : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (hc : closOf r = some (n, f0)) : (∃ fr, fs.frames[f0]? = some fr) ∧ ∃ nr, nodeRow fs n = some nr ∧ StepRow nr := by
  have hrow := hwf.rows v r hr
  cases r with
  | lam n f =>
    cases hc
    obtain ⟨⟨e, a, x, he, hr'⟩, fr, hf, -⟩ := hrow
    exact ⟨⟨fr, hf⟩, .lam a x, by unfold nodeRow; rw [he]; exact congrArg some hr', trivial⟩
  | pi n f =>
    cases hc
    obtain ⟨⟨e, a, x, he, hr'⟩, fr, hf, -⟩ := hrow
    exact ⟨⟨fr, hf⟩, .pi a x, by unfold nodeRow; rw [he]; exact congrArg some hr', trivial⟩
  | thunk n f =>
    cases hc
    obtain ⟨⟨e, he, hal⟩, fr, hf, -⟩ := hrow
    refine ⟨⟨fr, hf⟩, e.row, by unfold nodeRow; rw [he]; rfl, ?_⟩
    cases h : e.row <;> rw [h] at hal <;> first | trivial | cases hal
  | _ => cases hc

/-- The origin of a closure's type. -/
theorem SubjP.clos (hwf : fs.WF) {I : IdMap} {v n f0 f : Nat} {r : VRec} {q : T2 × Pend2} (hr : fs.vals[v]? = some r) (hc : closOf r = some (n, f0)) (ht : TrimAt fs n f0 f) (ha : NM.assoc (.node n f) fs.c.t.tyf = some q) (hk : EntOK I fs (.node n f, q)) : SubjP fs v q := by
  have hn : (∀ a b c, nodeRow fs n ≠ some (.app a b c)) → q.2 = Option.none := fun h => by
    have q1 := hk.pend
    cases e : q.2 with
    | none => rfl
    | some p => dsimp only at q1; rw [e] at q1; obtain ⟨-, -, -, a, b, c, h3⟩ := q1; exact absurd h3 (h a b c)
  cases r with
  | thunk n' f' =>
    cases hc
    by_cases h : ∃ a b c, nodeRow fs n = some (.app a b c)
    · obtain ⟨a, b, c, h⟩ := h; exact .thunk n f0 f a b c hr h ht ha
    · have h' : ∀ a b c, nodeRow fs n ≠ some (.app a b c) := fun a b c e => h ⟨a, b, c, e⟩
      exact .none (hn h') _ hr (by simp [VRec.kind]) fun n f e => by cases e; exact h'
  | lam n' f' =>
    cases hc
    obtain ⟨⟨e, a, x, he, hr'⟩, -⟩ := hwf.rows v _ hr
    exact .none (hn fun a b c q => by unfold nodeRow at q; rw [he] at q; cases hr'.symm.trans (Option.some.inj q)) _ hr (by simp [VRec.kind]) fun n f e => nomatch e
  | pi n' f' =>
    cases hc
    obtain ⟨⟨e, a, x, he, hr'⟩, -⟩ := hwf.rows v _ hr
    exact .none (hn fun a b c q => by unfold nodeRow at q; rw [he] at q; cases hr'.symm.trans (Option.some.inj q)) _ hr (by simp [VRec.kind]) fun n f e => nomatch e
  | _ => cases hc

set_option maxHeartbeats 8000000 in
/-- **`infer_val_full_x`** is the model's `inferP2`. -/
theorem infer_valX_wp (H : FulCtx hctx hD hX slot S Tf Th nn Cv InN InP Ck Wh Iv Sx cmp Lp Rl N) (hH : HitN InN) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108, 95, 120]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs
      (fun q fs' I' => Runs (ivFM slot cmp Wh Iv InN InP Ck v) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ SubjP fs' v q) s') X s := by
  have hops := lvlOps_ok slot
  have hio := lvlInst_ok slot
  have hV := H.chk.env
  have hE := H.chk.ev
  have hX' := h.evc.hX
  have hTl : FyIn C fun e => (Tf e).withLsp c := H.fy.withLsp
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  have hrD : rowD fs v = r := NM.L2.rowD_of hr
  obtain ⟨tg, hrng⟩ := h.vtag hv.1 hr
  have hrow := h.wf.rows v r hr
  have hz : r ≠ .none := fun e => by rw [e] at hrng; exact hrng.elim
  obtain ⟨k8, k13, -⟩ := tagW_kind hrng
  have hR0 := hTl.get h.tab
  unfold Fd; rw [Nm.F_infer_val_full_x hctx]
  show wp (Nm.l_infer_val_full_x C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val_full_x, Nm.s_infer_val_full_x]
  refine wp_ev (a := ty.col 5 v) (by exact h.vtyf hv) ?_
  by_cases hcl : ∃ n f0, closOf r = some (n, f0)
  · -- a closure
    obtain ⟨n, f0, hcl⟩ := hcl
    obtain ⟨⟨fr, hfr⟩, nr, hnr, hst⟩ := closNode h.wf hr hcl
    refine wp_ite (fun q0 => ?_) fun q0 => ?_
    rotate_left
    · obtain ⟨f, p, t1, t2, t3⟩ := EPre.vtyfC (T := fun e => (Tf e).withLsp c) hTl h hr hcl q0
      have hk := hR0.kok _ (NM.assoc_mem t2)
      exact wp_pure ⟨p, fs, I, ty, ⟨runs_ivf_clos hrD hcl (hH fs n f0 f nr p h.wf hnr hst t1 t2), hk.ty, t3, .clos h.wf hr hcl t1 t2 hk⟩, .refl h⟩
    have hw : ld32 C s.mem (I.V v <<< (5 : Nat)) = some (I.N n) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.F f0) ∧ n < nn ∧ (tagW r = 13 ∨ tagW r = 9 ∨ tagW r = 8) := by
      cases r with
      | thunk n' f' => cases hcl; obtain ⟨g1, g2, -⟩ := h.vrow hv.1 hr rfl; exact ⟨g1, g2, hrng.1, .inl rfl⟩
      | lam n' f' => cases hcl; obtain ⟨g1, g2, -⟩ := h.vrow hv.1 hr rfl; exact ⟨g1, g2, hrng.1, .inr (.inr rfl)⟩
      | pi n' f' => cases hcl; obtain ⟨g1, g2, -⟩ := h.vrow hv.1 hr rfl; exact ⟨g1, g2, hrng.1, .inr (.inl rfl)⟩
      | _ => cases hcl
    obtain ⟨g1, g2, hnn, htg⟩ := hw
    refine wp_ev (a := tagW r) (by exact tg) (wp_retS (wp_seqM (fun vs s1 => ∃ q fs1 I1 ty1, vs = [tyW I1 q.1, tagW r, I.V v] ∧ s1.clock ≤ N ∧ TyR I1 fs1 q.1 ∧ NodO fs1 n f0 q ∧ Runs (fun i => InN i n f0) fs q fs1 ∧
      EStep (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ?_))
    · refine wp_ite (fun q => absurd q (by rcases htg with e | e | e <;> rw [e] <;> decide)) fun _ => wp_ite (fun q => absurd q (by rcases htg with e | e | e <;> rw [e] <;> decide)) fun _ => ?_
      refine wp_ev (a := I.N n) (by exact g1) (wp_ev (a := I.F f0) (by exact g2) (wp_callC (N := N) hN (fun hl => H.inn c ty b s.dec I fs n f0 fr hl h.dec hnn hfr) ?_))
      rintro _ s1 hc1 ⟨q, fs1, I1, ty1, ⟨a1, a2, rfl, a4⟩, st1⟩
      exact wp_pure ⟨q, fs1, I1, ty1, rfl, hc1, a2, a4, a1, st1⟩
    rintro _ s1 ⟨q, fs1, I1, ty1, rfl, hc1, a2, a4, a1, st1⟩
    obtain ⟨f, t1, t2⟩ := a4.me nr (nodeRow_le st1.le hnr) hst
    have hv1 : VOK fs1 v := ⟨hv.1, st1.le.vlt hv.2⟩
    have hr1 := st1.le.vals v _ hr
    have hk := (hTl.get st1.pre.tab).kok _ (NM.assoc_mem t2)
    exact vtyf_clos_wp (T := fun e => (Tf e).withLsp c) hV hTl st1.pre hv1 hr1 hcl t1 t2 (st1.ext.V v hv.2).symm rfl fun s' ty' st' =>
      ⟨q, fs1, I1, ty', ⟨runs_ivf_clos hrD hcl a1, a2, rfl, .clos st1.pre.wf hr1 hcl t1 t2 hk⟩, st1.trans' st'⟩
  -- a value with a memo of its own
  have hcl : r.isClos = false := by cases r <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hcl
  have hty := hR0.plain v r hv.1 hr hcl
  have sub : ∀ {q : T2 × Pend2} {fs' : State} {I' : IdMap}, fs'.vals[v]? = some r → NM.assoc (.val v) fs'.c.t.tyf = some q → EntOK I' fs' (.val v, q) → SubjP fs' v q := by
    intro q fs' I' hr' ha hk
    by_cases k7 : r.kind = 7
    · obtain ⟨hd, as, rfl⟩ : ∃ hd as, r = .app hd as := by cases r <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp [VRec.kind] at k7)
      exact .app hd as hr' ha
    · refine .none ?_ r hr' k7 fun n f e => by rw [e] at hcl; cases hcl
      have q1 := hk.pend
      cases e : q.2 with
      | none => rfl
      | some p => dsimp only at q1; rw [e] at q1; obtain ⟨-, -, -, a, b, h3⟩ := q1; rw [hr'] at h3; cases h3; exact absurd rfl k7
  rw [hty]
  refine wp_ite (fun q0 => ?_) fun q0 => ?_
  rotate_left
  · cases ha : NM.assoc (TKey.val v) fs.c.t.tyf with
    | none => rw [ha] at q0; exact absurd rfl q0
    | some q =>
      have hk := hR0.kok _ (NM.assoc_mem ha)
      exact wp_pure ⟨q, fs, I, ty, ⟨runs_ivf_memo hrD hcl hz (runs_tyf_hit ha), hk.ty, rfl, sub hr ha hk⟩, .refl h⟩
  have hmiss : NM.assoc (TKey.val v) fs.c.t.tyf = none := by
    cases ha : NM.assoc (TKey.val v) fs.c.t.tyf with
    | none => rfl
    | some q => rw [ha] at q0; exact absurd q0 (h.tyw32 (hR0.kok _ (NM.assoc_mem ha)).ty).2
  refine wp_ev (a := tagW r) (by exact tg) (wp_retS (wp_seqM (fun vs s1 => ∃ q e fs1 I1 ty1, vs = [tyW I1 q.1, tagW r, I.V v] ∧ PendE fs1 (.val v) q e ∧ EntOK I1 fs1 (.val v, q) ∧ Runs (ivSt slot cmp Wh Iv InN InP Ck v r) fs q fs1 ∧
    EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ?_))
  rotate_left
  · rintro _ s1 ⟨q, e, fs1, I1, ty1, rfl, hpe, hent, run, st1⟩
    refine vtyf_put_wp (T := fun e => (Tf e).withLsp c) hV hTl st1.pre hent hpe (st1.ext.V v hv.2).symm rfl fun s' ty' st' => ?_
    have hst := st1.trans' st'
    generalize hq' : (NM.assoc (TKey.val v) fs1.c.t.tyf).getD q = q' at hst st' ⊢
    have ha : NM.assoc (.val v) (setT (addTf (.val v) q') fs1).c.t.tyf = some q' := (assoc_consE (x := .val v)).trans (ite_eq_left rfl)
    have hk := (hTl.get hst.pre.tab).kok _ (NM.assoc_mem ha)
    exact ⟨q', _, I1, ty', ⟨runs_ivf_memo hrD hcl hz (runs_tyf_new hmiss run hq'), hk.ty, rfl, sub (hst.le.vals v _ hr) ha hk⟩, hst⟩
  -- the types without an origin
  have hK : ∀ {fs' : State}, fs.Le fs' → FkOK fs' (.val v) := fun {fs'} hle => ⟨⟨hv.1, hle.vlt hv.2⟩, fun r' e => by cases (hle.vals v _ hr).symm.trans e; exact hcl⟩
  refine wp_ite (fun q8 => ?_) fun q8 => ?_
  · -- an atom
    have hat : 1 ≤ r.kind ∧ r.kind ≤ 4 := (tagW_atom hrng).mp (by rw [BitVec.lt_def, show (8 : W).toNat = 8 from rfl] at q8; rw [BitVec.le_def, show (7 : W).toNat = 7 from rfl]; omega)
    have e : Fd (σ := σ) C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 116, 111, 109]) [I.V v, tagW r] = Nm.l_infer_atom C (I.V v) (tagW r) := by unfold Fd; rw [Nm.F_infer_atom hctx]; rfl
    rw [e]
    refine wp_callC (N := N) hN (fun _ => infer_atom_wp hio hV hE (H.ct c).rd (H.ct c).genRd (instAt_lvl hctx hD hX H.one slot S _) (H.cfg c) h.dec hv hr hat) ?_
    rintro _ s1 _ ⟨t, fs1, I1, ty1, ⟨a1, ht, rfl⟩, st1⟩
    exact wp_pure ⟨(.val t, none), [], fs1, I1, ty1, rfl, PendE.none', ⟨hK st1.le, ht, trivial⟩, runs_ivs_atom hat a1, st1⟩
  have hk7 : r.kind = 7 ∨ r.kind = 8 := by
    cases r with
    | none => exact absurd rfl hz
    | lam | pi | thunk => cases hcl
    | app => exact .inl rfl
    | proj => exact .inr rfl
    | sort | const | var => exact absurd (by simp only [tagW]; decide) q8
    | lit k x =>
      refine absurd ?_ q8
      have q := (tagW_atom hrng).mpr ⟨by simp [VRec.kind], by simp [VRec.kind]⟩
      rw [BitVec.le_def, show (7 : W).toNat = 7 from rfl] at q
      rw [BitVec.lt_def, show (8 : W).toNat = 8 from rfl]; omega
  cases r with
  | app hd as =>
    refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q) fun q => absurd (show ((0 : W) ||| (0 ||| 0)) = 0 by decide) q
    obtain ⟨⟨⟨hd0, hdl⟩, -⟩, -, -⟩ := hrow
    have hhd : VOK fs hd := ⟨hd0, Nat.lt_trans hdl hv.2⟩
    have g3 := h.vhead hv.1 hr
    refine ivOrigin_wp hN h hv (fun s1 f n hc1 m1 m2 ho hf hn hap => ?_) fun s1 o hc1 m1 m2 ho => ?_
    · -- the origin's type
      refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
      have st1 := (EStep.refl h).at (s' := s1) m1 m2
      obtain ⟨frn, hfrn⟩ := NM.L2.get_of_lt hf
      have F32 := h.F32 hf
      have N32 := h.N32 hn
      refine wp_seqS (wp_callC (N := N) hc1 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s1.mem s1.ffi I fs (fun q fs' I' => Runs (fun i => InN i n f) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ NodO fs' n f q) s') (fun hl => ?_) ?_)
      · show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [pair (I.F f) (I.N n) &&& 4294967295, pair (I.F f) (I.N n) >>> (32 : Nat), 1]) _ _ _
        rw [pair_lo F32 N32, pair_hi F32 N32]
        exact H.inn c ty b s1.dec I fs n f frn hl st1.pre.dec hn hfrn
      rintro _ s2 hc2 ⟨q, fs2, I2, ty2, ⟨a1, a2, rfl, a4⟩, st2⟩
      have st12 := st1.trans st2
      have hv2 : VOK fs2 v := ⟨hv.1, st12.le.vlt hv.2⟩
      refine wp_pure ?_
      have hap2 : ∃ a x hd, nodeRow fs2 n = some (.app a x hd) := by obtain ⟨a, x, hd, e⟩ := hap; exact ⟨a, x, hd, nodeRow_le st12.le e⟩
      have B := ivOrg_wp (Tf := fun e => (Tf e).withLsp c) (tg := 11) hV hTl hc2 st2.pre hv2 (st12.le.vals v _ hr) (st12.le.flt hf) hn hap2 a4 a2
      rw [st12.ext.V v hv.2, st12.ext.F f hf, st12.ext.N] at B
      refine B.imp ?_ fun _ _ _ x => x
      rintro x s3 q3
      cases x with
      | norm vs =>
        obtain ⟨e, I3, ty3, rfl, hc3, b1, b2, b3, st3⟩ := q3
        exact ⟨q, e, fs2, I3, ty3, by rw [← b3]; rfl, b1, b2, runs_ivs_org ho a1, st12.trans' st3⟩
      | _ => exact q3.elim
    · -- the walk
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      have st1 := (EStep.refl h).at (s' := s1) m1 m2
      refine wp_ev (a := I.V hd) (by show ld32 C s1.mem _ = _; rw [m1]; exact g3) (wp_seqS (wp_callC (N := N) hc1 (fun hl => H.inv c ty b s1.dec I fs hd hl st1.pre.dec hhd) ?_))
      rintro _ s2 hc2 ⟨q, fs2, I2, ty2, ⟨a1, a2, rfl, a4⟩, st2⟩
      have st2 := st1.trans (st2 : EStep _ _ nn ty b s1.mem s1.ffi I fs ty2 s2 I2 fs2)
      have h2 := st2.pre
      have hv2 : VOK fs2 v := ⟨hv.1, st2.le.vlt hv.2⟩
      have hr2 := st2.le.vals v _ hr
      have eV2 := st2.ext.V v hv.2
      have hhd2 : VOK fs2 hd := ⟨hd0, st2.le.vlt hhd.2⟩
      refine wp_pure ?_
      -- the block for the origin
      have ose : SSE = 148176367616 := rfl
      have osb : SSBn = 143881404416 := rfl
      have t1 := h2.top.lo; have t2 := h2.top.hi; have t3 := h2.top.al
      refine wp_ev (a := b) (by exact h2.ss.1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun hle => ?_)
      have hle : b.toNat ≤ 148176367616 := by
        have hle : ¬ (148176367616 : W) < b := hle
        rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at hle; omega
      have e16 : (b + 16).toNat = b.toNat + 16 := addK b 16 (by omega)
      obtain ⟨u1, hm1⟩ := (EMid.refl h2).room hV (b2 := b + 16) ⟨by omega, by omega, by omega⟩ (by omega)
      refine wp_upd (m := upd1 s2.mem GSS (b + 16)) (by exact u1) ?_
      obtain ⟨m3, w1, hm3, w2, -⟩ := hm1.wr hV (p := b) (w := 0) t3 (Nat.le_refl _) t1 (by omega) (by decide)
      refine wp_upd (m := m3) (by exact w1) ?_
      have hog : OgOK b (b + 16) := ⟨t3, t1, by omega⟩
      generalize hs3 : ({ mem := m3, clock := s2.clock, ffi := s2.ffi } : St σ) = s3
      have hs3' : ({ ({ s2 with mem := upd1 s2.mem GSS (b + 16) } : St σ) with mem := m3 } : St σ) = s3 := hs3
      rw [hs3'] at hm3
      have w2 : ld32 C s3.mem b = some 0 := by rw [← hs3]; exact w2
      have hc3 : s3.clock ≤ N := by rw [← hs3]; exact hc2
      have h3 := hm3.pre
      have hkok : ∀ e ∈ fs2.c.t.tyf, EntOK I2 fs2 e := fun e he => (hTl.get h2.tab).kok e (by simpa using he)
      refine wp_ev (a := nw c.n) (by exact h3.lspn) ?_
      have g3' : ld32 C s3.mem (I.V v <<< (5 : Nat) + 8) = some (I2.V hd) := by rw [← eV2]; exact h3.vhead hv2.1 hr2
      -- after the origin
      have rest : ∀ (s4 : St σ) (ty4 : Gh) (I4 : IdMap) (c4 : Lsp), s4.clock ≤ N → c.Le c4 → OgAt C s4.mem I4 fs2 c4.n b q.1 q.2 → OMid (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c4) nn ty2 b (b + 16) s3.mem s3.ffi I2 fs2 ty4 s4 I4 fs2 →
          wp ((fun x : List W => PM.ev (fun s => ld32 C s.mem (x.getD 6 0 <<< (5 : Nat) + 20)) fun v => PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (ivBody C) (v >>> (16 : Nat) :: 0 :: x)).seqS (ivEnd C)))
              [nw c.n, b, 0, o, tyW I2 q.1, 11, I.V v]) (normQ fun vs s' => vs.length = 7 ∧ vs.drop 2 = vs.drop 2 ∧ ∃ q' e fs1 I1 ty1, vs = [nw c.n, b, 0, o, tyW I1 q'.1, 11, I.V v] ∧ PendE fs1 (.val v) q' e ∧ EntOK I1 fs1 (.val v, q') ∧
                Runs (ivSt slot cmp Wh Iv InN InP Ck v (.app hd as)) fs q' fs1 ∧ EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) X s4 := by
        intro s4 ty4 I4 c4 hc4 hle4 hO4 ho4
        have h4 := ho4.mid.pre
        have eV4 : I4.V v = I.V v := (ho4.mid.ext.V v hv2.2).trans eV2
        obtain ⟨tr4, tw4⟩ := TyR.ext a2 ho4.mid.ext ho4.mid.le
        obtain ⟨w, w', -, g5, g6, -, -, -⟩ := h4.args hv2.1 hr2
        refine wp_ev (a := w') (by show ld32 C s4.mem (I.V v <<< (5 : Nat) + 20) = _; rw [← eV4]; exact g5) (wp_popS (wp_seqS ?_))
        rw [g6, ← tw4, ← eV4]
        refine ivLoop_wp H.chk H.inv H.wn H.wh (fun {g m φ I fs} hj => by rw [H.grade] at hj; exact (H.ty.get hj).chp) H.sub (H.lsp []) hc4 h4 hog hv2 hr2 tr4 hO4 ?_
        rintro y s5 hc5 ⟨t', p', fs5, I5, ty5, c5, run, r2, rfl, r4, r5, r6⟩
        have hm5 := (hm3.omid (Nat.le_refl _) ho4).omid (Nat.le_refl _) r6
        have hv5 : VOK fs5 v := ⟨hv.1, r6.mid.le.vlt hv2.2⟩
        have eV5 : I5.V v = I4.V v := r6.mid.ext.V v hv2.2
        have B := ivEnd_wp (s7 := s5) (cnt := nw as.length) (i := nw as.length) (o := o) (tg := 11) hV H.fy H.lsp hc5 h2.top hog h2.tab.2 (hle4.trans r4) hm5 hv5 (r6.mid.le.vals v _ hr2) r2 r5
        rw [eV5] at B
        refine B.imp ?_ fun _ _ _ x => x
        rintro x s6 q6
        cases x with
        | norm vs =>
          obtain ⟨rfl, hc6, e, ty6, b1, b2, st6⟩ := q6
          exact ⟨rfl, rfl, (t', p'), e, fs5, I5, ty6, rfl, b1, b2, runs_ivs_app hrD ho a1 run, st2.trans' st6⟩
        | _ => exact q6.elim
      have done : ∀ {s' : St σ} {vs : List W}, (∃ q' e fs1 I1 ty1, vs = [nw c.n, b, 0, o, tyW I1 q'.1, 11, I.V v] ∧ PendE fs1 (.val v) q' e ∧ EntOK I1 fs1 (.val v, q') ∧
                Runs (ivSt slot cmp Wh Iv InN InP Ck v (.app hd as)) fs q' fs1 ∧ EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) →
          ∃ q e fs1 I1 ty1, vs.tail.tail.tail.tail = [tyW I1 q.1, 11, I.V v] ∧ PendE fs1 (.val v) q e ∧ EntOK I1 fs1 (.val v, q) ∧ Runs (ivSt slot cmp Wh Iv InN InP Ck v (.app hd as)) fs q fs1 ∧
            EStep (lvlSvc hctx hD hX slot S) ((Tf e).withLsp c) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 := by
        rintro s' vs ⟨q', e, fs1, I1, ty1, rfl, x⟩
        exact ⟨q', e, fs1, I1, ty1, rfl, x⟩
      cases hq : q.1 with
      | val t =>
        have a2' : VOK fs2 t := by rw [hq] at a2; exact a2
        obtain ⟨tt, t1', t2'⟩ := h3.tagLt a2'
        have hn0 : q.2 = none := a4.val hkok hq
        refine wp_ev (a := tt) (by exact t1') (wp_popS (wp_seqS (wp_ite (fun e => absurd e t2') fun _ => wp_pure ?_)))
        have B := rest s3 ty2 I2 c hc3 (.refl _) (by rw [hn0]; exact w2) (.refl h3 hog)
        rw [hq] at B
        refine B.imp ?_ fun _ _ _ x => x
        rintro x s6 q6
        cases x with
        | norm vs => exact done q6.2.2
        | _ => exact q6.elim
      | lamTy n0 f1 =>
        have a2' : TyR I2 fs2 (.lamTy n0 f1) := by rw [hq] at a2; exact a2
        obtain ⟨h0, dn, bn, hnl⟩ := id a2'
        refine wp_ev (a := 10) (by exact (h3.lmRd h0 hnl).tag) (wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun e => absurd rfl e)))
        refine wp_ev (a := I2.V hd) (by exact g3') (wp_callC (N := N) hc3 (Q' := fun _ s' => ∃ I' ty' c', c.Le c' ∧ OgAt C s'.mem I' fs2 c'.n b q.1 q.2 ∧
            OMid (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c') nn ty2 b (b + 16) s3.mem s3.ffi I2 fs2 ty' s' I' fs2) (fun _ => ?_) ?_)
        · show wp (Nm.l_og_of_subject C (I2.V hd) (tyW I2 (.lamTy n0 f1)) b) _ _ _
          rw [← hq]
          exact og_of_subject_wp (s := s3.dec) hV H.fy H.lsp h3.dec hhd2 a4 a2 hog w2
        rintro _ s4 hc4 ⟨I4, ty4, c4, x1, x2, x3⟩
        refine wp_pure ?_
        have B := rest s4 ty4 I4 c4 hc4 x1 x2 x3
        rw [hq] at B
        refine B.imp ?_ fun _ _ _ x => x
        rintro x s6 q6
        cases x with
        | norm vs => exact done q6.2.2
        | _ => exact q6.elim
  | proj sn i subj =>
    refine wp_ite (fun _ => wp_ite (fun q => absurd (show (12 : W) = 11 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q) fun q => absurd (show ((0 : W) ||| (0 ||| 0)) = 0 by decide) q
    obtain ⟨hs0, hsl⟩ := hrow
    have hsb : VOK fs subj := ⟨hs0, Nat.lt_trans hsl hv.2⟩
    obtain ⟨g1, g2, g3⟩ := h.vrow hv.1 hr rfl
    refine wp_ev (a := I.V subj) (by exact g2) (wp_callC (N := N) hN (fun hl => H.inv c ty b s.dec I fs subj hl h.dec hsb) ?_)
    rintro _ s1 hc1 ⟨q, fs1, I1, ty1, ⟨a1, a2, rfl, -⟩, st1⟩
    have st1 : EStep _ _ nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
    obtain ⟨g1, g2, g3⟩ := st1.pre.vrow hv.1 (st1.le.vals _ _ hr) rfl
    rw [st1.ext.V v hv.2] at g1 g2 g3
    refine wp_ev (a := nw sn) (by exact g1) (wp_ev (a := nw i) (by exact g3 rfl) (wp_ev (a := I1.V subj) (by exact g2) (wp_popS ?_)))
    obtain ⟨t, p⟩ := q
    cases t with
    | lamTy n0 f1 => exact wp_call ((infer_proj_lam_wp (s := s1.dec) (Q := fun _ _ => False) st1.pre.dec a2).imp (fun _ _ q => q.elim) fun _ _ _ q => wp_throw q)
    | val tp =>
      have h1' : EPre (lvlSvc hctx hD hX slot S) ((Th 0).withLsp c) nn ty1 b s1 I1 fs1 := by rw [← H.grade]; exact st1.pre
      refine wp_callC (N := N) hc1 (fun hl => infer_proj_wp (Tf := fun ch => (Th ch).withLsp c) (ch := 0) (Sx := Sx) (Iv := Iv) H.cmpOk H.one hV H.ty.withLsp hE (by rw [← H.grade]; exact H.leq c) (by rw [← H.grade]; exact H.ct c) (by rw [← H.grade]; exact H.wn c)
        (by rw [← H.grade]; exact H.iop c) (Nat.le_of_lt hl) h1'.dec hrng.1 hrng.2.1 a2 ⟨hsb.1, st1.le.vlt hsb.2⟩) ?_
      rintro _ s2 _ ⟨t, fs2, I2, ty2, ⟨a5, -, ht, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := by rw [H.grade]; exact st2
      refine wp_pure ⟨(.val t, none), [], fs2, I2, ty2, rfl, PendE.none', ⟨hK (st1.le.trans st2.le), ht, trivial⟩, runs_ivs_proj a1 (a5.eq fun k => ?_), st1.trans st2⟩
      have e : Wh k = fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v := funext (H.wh k)
      exact congrFun (by rw [e]) fs1
  | _ => exfalso; simp [VRec.kind] at hk7
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer_valX_wp
