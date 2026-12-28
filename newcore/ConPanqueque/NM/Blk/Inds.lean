import ConPanqueque.NM.Blk.EqOk
import ConPanqueque.NM.Blk.Open
import ConLeche.Model.Inductives.BlockFormers

/-!
# The type formers of a block

**`instPis_self`**: a telescope at its own variables gives their types.  **`checkBlockInds_ok`**: stage 1 from the
answers member by member.  **`inds_env`**: what the environment with the formers finds.
-/

namespace NM.Blk
open ConLeche

/-- **A telescope at its own variables.** -/
theorem instPis_self : ∀ {n : Nat} {T : Expr} {i : Nat} {fvs : List Expr} {B : Expr}, openPisAtFvars n T i = some (fvs, B) → Expr.instPisAt fvs T = some (fvs.map Expr.fvarTypeD, B)
  | 0, T, i, fvs, B, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, T, i, fvs, B, h => by
    cases T with
    | forallE dom body =>
      simp only [openPisAtFvars] at h
      split at h
      · rename_i fvs' e' q
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        show (Expr.instPisAt fvs' _).map _ = _
        rw [instPis_self q]; rfl
      · exact nomatch h
    | _ => exact nomatch h

theorem instPis_len : ∀ {as : List Expr} {T : Expr} {ds : List Expr} {r : Expr}, Expr.instPisAt as T = some (ds, r) → ds.length = as.length
  | [], T, ds, r, h => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; rfl
  | a :: as, T, ds, r, h => by
    cases T with
    | forallE dom body =>
      simp only [Expr.instPisAt, Option.map_eq_some_iff] at h
      obtain ⟨⟨ds', r'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [List.length_cons, List.length_cons, instPis_len h1]
    | _ => exact nomatch h

theorem instMax_at : ∀ (as : List Expr) (e : Expr), instMax as e = Expr.instPisAt as e
  | [], _ => rfl
  | a :: as, .forallE d b => by rw [instMax, Expr.instPisAt, instMax_at as]
  | _ :: _, .bvar _ | _ :: _, .sort _ | _ :: _, .const _ _ | _ :: _, .app _ _ | _ :: _, .lam _ _ | _ :: _, .letE _ _ _ | _ :: _, .lit _ | _ :: _, .proj _ _ _ | _ :: _, .fvar _ _ => rfl

variable {ops : CheckerOps CheckM} {env : Env}

/-- The parameters agree when every comparison says yes. -/
theorem domsAt_ok {off : Nat} {ds doms : List Expr} : ∀ {n : Nat}, (∀ j, j < n → ∃ a b, ds[j]? = some a ∧ doms[j]? = some b ∧ ops.isDefEq env (off + j) a b = .ok true) → checkBlockDomsAt ops env off ds doms n = .ok ()
  | 0, _ => rfl
  | n + 1, h => by
    obtain ⟨a, b, h1, h2, h3⟩ := h n (Nat.lt_succ_self n)
    unfold checkBlockDomsAt
    simp only [h1, h2, h3, unwrapOr, bind, Except.bind, pure, Except.pure, if_true, ite_true]
    exact domsAt_ok fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- **One member.** -/
theorem blockTele_ok {nP : Nat} {ms : MemberShape} {s : Level} {ds : List Expr} (h1 : checkConstantVal ops env ms.cvT = .ok ()) (h2 : ms.cvT.type.stripPis (nP + ms.nIdx) = some (ds, .sort s)) :
    checkBlockTele ops env nP ms = .ok (ms.cvT, s) := by
  unfold checkBlockTele checkSumTele
  simp only [h1, h2, unwrapOr, bind, Except.bind, pure, Except.pure, beq_self_eq_true, if_true, ite_true]

theorem blockTeles_ok {nP : Nat} : ∀ {l : List MemberShape} {S : List Level}, l.length = S.length → (∀ i (h : i < l.length) (h' : i < S.length), checkConstantVal ops env l[i].cvT = .ok () ∧ ∃ ds, l[i].cvT.type.stripPis (nP + l[i].nIdx) = some (ds, .sort S[i])) →
    checkBlockTeles ops env nP l = .ok ((l.map (·.cvT)).zip S)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | ms :: l, s :: S, hl, h => by
    obtain ⟨h1, ds, h2⟩ := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have ih := blockTeles_ok (l := l) (S := S) (Nat.succ.inj hl) fun i a b => h (i + 1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b)
    unfold checkBlockTeles
    simp only [blockTele_ok (ms := ms) (s := s) h1 h2, ih, bind, Except.bind, pure, Except.pure]
    rfl

/-- **The other members agree with member 0.** -/
theorem blockAgree_ok {nP : Nat} {cv0 : ConstantVal} {s0 : Level} {tv : List Expr} {tr : Expr} (h0 : openPisAtFvars nP cv0.type 0 = some (tv, tr)) : ∀ {l : List (ConstantVal × Level)},
    (∀ q ∈ l, (∃ ds r, Expr.instPisAt tv q.1.type = some (ds, r) ∧ checkBlockDomsAt ops env 0 ds (tv.map Expr.fvarTypeD) nP = .ok ()) ∧ Level.isEquiv q.2 s0 = true) → checkBlockAgree ops env nP cv0 s0 l = .ok ()
  | [], _ => rfl
  | (cv, s) :: l, h => by
    obtain ⟨⟨ds, r, h1, h2⟩, h3⟩ := h _ List.mem_cons_self
    have h1 : Expr.instPisAt tv cv.type = some (ds, r) := h1
    have h3 : Level.isEquiv s s0 = true := h3
    unfold checkBlockAgree
    simp only [h0, h1, h2, h3, unwrapOr, bind, Except.bind, pure, Except.pure, if_true, ite_true]
    exact blockAgree_ok h0 fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **Stage 1.** -/
theorem checkBlockInds_ok {p : BlockShape} {isRec : Bool} {S : List Level} (hl : p.members.length = S.length) (hn : 0 < S.length)
    (h1 : ∀ i (h : i < p.members.length) (h' : i < S.length), checkConstantVal ops env p.members[i].cvT = .ok () ∧ ∃ ds, p.members[i].cvT.type.stripPis (p.nP + p.members[i].nIdx) = some (ds, .sort S[i]))
    {tv : List Expr} {tr : Expr} (h0 : openPisAtFvars p.nP (p.members[0]'(hl ▸ hn)).cvT.type 0 = some (tv, tr))
    (h2 : ∀ i (h : i < p.members.length) (h' : i < S.length), 0 < i → (∃ ds r, Expr.instPisAt tv p.members[i].cvT.type = some (ds, r) ∧ checkBlockDomsAt ops env 0 ds (tv.map Expr.fvarTypeD) p.nP = .ok ()) ∧ Level.isEquiv S[i] S[0] = true) :
    checkBlockInds ops env p isRec = .ok (consBlockInds (p.withSort S[0]) isRec (p.members.map (·.declared)) 0 env, p.withSort S[0]) := by
  unfold checkBlockInds
  cases hm : p.members with
  | nil => rw [hm] at hl; simp at hl; omega
  | cons ms0 rest =>
    cases S with
    | nil => exact absurd hn (Nat.not_lt_zero _)
    | cons s0 S =>
      simp only [hm] at h1 h2 h0 hl
      obtain ⟨a1, ds, a2⟩ := h1 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have b1 := blockTele_ok (ops := ops) (env := env) (nP := p.nP) (ms := ms0) (s := s0) a1 a2
      have b2 := blockTeles_ok (ops := ops) (env := env) (nP := p.nP) (l := rest) (S := S) (Nat.succ.inj hl) fun i a b => h1 (i + 1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b)
      have b3 : checkBlockAgree ops env p.nP ms0.cvT s0 ((rest.map (·.cvT)).zip S) = .ok () := blockAgree_ok h0 fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < rest.length ∧ i < S.length := by
          have : i < min rest.length S.length := by simpa using hi
          omega
        have := h2 (i + 1) (Nat.succ_lt_succ hi'.1) (Nat.succ_lt_succ hi'.2) (Nat.succ_pos _)
        simpa using this
      simp only [b1, b2, b3, bind, Except.bind, pure, Except.pure]
      rfl

/-- **The environment with the formers.** -/
theorem inds_env (p : BlockShape) (isRec : Bool) (cvs : List ConstantVal) (env : Env) (hnd : (cvs.map (·.name)).Nodup) (hf : ∀ cv ∈ cvs, env.find? cv.name = none) :
    (∀ cv ∈ cvs, ∃ ci : ConstantInfo, (consBlockInds p isRec cvs 0 env).find? cv.name = some ci ∧ ci.toConstantVal = cv) ∧
    ∀ n ci, env.find? n = some ci → (consBlockInds p isRec cvs 0 env).find? n = some ci := by
  refine ⟨fun cv hc => ?_, fun n ci hn => ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    exact ⟨_, ConLeche.Model.consBlockInds_find_self p isRec cvs 0 env hnd j cv hj, rfl⟩
  · refine (ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hc e => ?_).trans hn
    have := hf cv hc
    rw [e, hn] at this; exact nomatch this
end NM.Blk
#print axioms NM.Blk.checkBlockInds_ok
#print axioms NM.Blk.inds_env
#print axioms NM.Blk.instPis_self
