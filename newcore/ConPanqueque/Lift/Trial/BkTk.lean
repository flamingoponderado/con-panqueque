import ConPanqueque.Lift.Trial.BkIn

/-!
# Trial: the rest of the term kit

**`Kx.tabs`** (`ix_tabs` = `targetAbs`), **`Kx.rapp`** (`ix_rapp` = `replaceApps` at the canonical holes), **`Kx.apps2`**, **`ixNodup_wp`** (`ix_nodup` = `Nodup`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)
open NM.Blk (opTabs opRapp)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

set_option maxRecDepth 8000

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.Ls.ldR {x : Kx V G g0 s} {l : W} {us : List Level} (h : x.Ls l us) : LdR l us x.g s x.Q := by
  obtain ⟨j, h1, h2, h3, -⟩ := h
  exact ⟨j, h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- **`ix_tabs`** is `targetAbs`. -/
theorem Kx.tabs (x : Kx V G g0 s) {e p l : W} {t : Expr} {names : List Name} {us : List Level} {hs : List Expr} (hd : x.D e t) (hp : x.Ts p hs) (h0 : hs ≠ []) (hl : x.Ls l us) (hM : x.Mem names) (hn : names.length ≤ hs.length) :
    wp (Nm.l_ix_tabs C e p l) (x.Ret NoW (IsN (targetAbs names us hs t))) X s := by
  dsimp only [Nm.l_ix_tabs, Nm.s_ix_tabs]
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  obtain ⟨e1, z, z1, z2, z3⟩ := y.par 68719478288 p (by decide) (by decide) (by decide) y3
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2, u3⟩ := z.par 68719478296 l (by decide) (by decide) (by decide) z3
  refine wp_upd e2 ?_
  have xu : ∀ k, x.Le k NoW u := fun k => ((xy k).trans (z1 k) (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)
  have c1 : upd1 (upd1 s2.mem 68719478288 p) 68719478296 l 68719478288 = p := by rw [upd1_ne _ _ (by decide), upd1_self]
  have c2 := upd1_self (upd1 s2.mem 68719478288 p) 68719478296 l
  have xd := fun k => (xu k).trans u.le_dec (Nat.le_refl _)
  have hR : TabR names us hs p u.g _ u.dec.Q := ⟨c1, by rw [show St.mem _ 68719478296 = l from c2]; exact ((xd 0).lvs hl).ldR, (xd 0).mem hM noImW, ((xd _).ts hp (Nat.le_refl _)).arrR h0, hn⟩
  exact u.walk (R := TabR names us hs p) hR (F := fun n => if n = 8 then some (opTabs names us hs) else none) u3 ((xu 0).den hd) (by decide) (go_tabs (fun _ q => q) rfl fun _ _ _ q => q) fun w s3 v t' v1 _ h1 h2 => wp_pure ⟨v, (xu _).trans (v1 _) (Nat.le_refl _), (show t' = _ from h1) ▸ h2⟩

/-- The names of `ix_rapp`: the members, or an array. -/
def Kx.RNs (x : Kx V G g0 s) (p n : W) (names : List Name) : Prop := (p = 0 ∧ x.Mem names) ∨ (n = nw names.length ∧ x.Nma p names)

theorem Kx.Nma.naR {x : Kx V G g0 s} {p : W} {ns : List Name} (h : x.Nma p ns) : NaR p ns x.g s x.Q :=
  ⟨⟨h.1.1, h.1.2.1, Nat.le_trans h.1.2.2 x.th⟩, fun j hj => by
    obtain ⟨w, w1, k, rfl, k1, k2⟩ := h.2 j hj
    exact ⟨k, w1, k1, k2⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`ix_rapp`** is `replaceApps` at the canonical holes. -/
theorem Kx.rapp (x : Kx V G g0 s) {e l p m : W} {t : Expr} {names : List Name} {us : List Level} {n : Nat} (hd : x.D e t) (hl : LdR l us x.g s x.Q) (hN : x.RNs p m names) (hS : x.S0) (hn : n + names.length < 2 ^ 32) :
    wp (Nm.l_ix_rapp C e l (nw n) p m) (x.Ret NoW (IsN (t.replaceApps (nestCanonSub names us n) 0 n))) X s := by
  dsimp only [Nm.l_ix_rapp, Nm.s_ix_rapp]
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  obtain ⟨e1, z, z1, z2, z3⟩ := y.par 68719478288 l (by decide) (by decide) (by decide) y3
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2, u3⟩ := z.par 68719478296 (nw n) (by decide) (by decide) (by decide) z3
  refine wp_upd e2 ?_
  obtain ⟨e3, v, v1, v2, v3⟩ := u.par 68719478304 p (by decide) (by decide) (by decide) u3
  refine wp_upd e3 ?_
  obtain ⟨e4, r, r1, r2, r3⟩ := v.par 68719478312 m (by decide) (by decide) (by decide) v3
  refine wp_upd e4 ?_
  have xr : ∀ k, x.Le k NoW r := fun k => ((((xy k).trans (z1 k) (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)).trans (v1 k) (Nat.le_refl _)).trans (r1 k) (Nat.le_refl _)
  have xd := fun k => (xr k).trans r.le_dec (Nat.le_refl _)
  have c1 : upd1 (upd1 (upd1 (upd1 s2.mem 68719478288 l) 68719478296 (nw n)) 68719478304 p) 68719478312 m 68719478288 = l := by rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
  have c2 : upd1 (upd1 (upd1 (upd1 s2.mem 68719478288 l) 68719478296 (nw n)) 68719478304 p) 68719478312 m 68719478296 = nw n := by rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
  have c3 : upd1 (upd1 (upd1 (upd1 s2.mem 68719478288 l) 68719478296 (nw n)) 68719478304 p) 68719478312 m 68719478304 = p := by rw [upd1_ne _ _ (by decide), upd1_self]
  have c4 := upd1_self (upd1 (upd1 (upd1 s2.mem 68719478288 l) 68719478296 (nw n)) 68719478304 p) 68719478312 m
  have hR : RapR names us n r.g _ r.dec.Q := by
    refine ⟨by rw [show St.mem _ 68719478288 = l from c1]; exact Kept.keep _ _ (xd 0).q hl, c2, (xd 0).s0 (fun h => h) hS, ?_, hn⟩
    rcases hN with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact .inl ⟨c3.trans q1, (xd 0).mem q2 noImW⟩
    · exact .inr ⟨c4.trans q1, by rw [show St.mem _ 68719478304 = p from c3]; exact ((xd x.top).nma q2 (Nat.le_refl _)).naR⟩
  exact r.walk (R := RapR names us n) hR (F := fun k => if k = 9 then some (opRapp (nestCanonSub names us n) n) else none) r3 ((xr 0).den hd) (by decide) (go_rapp (fun _ q => q) rfl fun _ _ _ q => q) fun w s3 v t' v1 _ h1 h2 => wp_pure ⟨v, (xr _).trans (v1 _) (Nat.le_refl _), (show t' = _ from h1) ▸ h2⟩

theorem Fd_xo_apps' (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 97, 112, 112, 115]) [a, b, c] = Nm.l_xo_apps C a b c := by unfold Fd; rw [Nm.F_xo_apps hctx]; rfl

/-- **`ix_apps2`**. -/
theorem Kx.apps2 (x : Kx V G g0 s) {f p q : W} {F : Expr} {as bs : List Expr} (hd : x.D f F) (hp : x.Ts p as) (hq : x.Ts q bs) (h1 : as.length < 2 ^ 32) (h2 : bs.length < 2 ^ 32) :
    wp (Nm.l_ix_apps2 C f p (nw as.length) q (nw bs.length)) (x.Ret NoW (IsN ((F.mkAppN as).mkAppN bs))) X s := by
  dsimp only [Nm.l_ix_apps2, Nm.s_ix_apps2]
  rw [Fd_xo_apps' G.hctx]
  refine wp_retS (wp_seqS (x.call (x.dec.apps ((x.le_dec (k := 0) (Z := NoW)).den hd) ((x.le_dec (k := x.top) (Z := NoW)).ts hp (Nat.le_refl _)) h1) fun w s1 y y1 hw => wp_pure ?_))
  show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 97, 112, 112, 115]) [w, q, nw bs.length]) _ _) _ _ _
  rw [Fd_xo_apps' G.hctx]
  refine y.call (y.dec.apps ((y.le_dec (k := 0) (Z := NoW)).den hw) ((y.le_dec (k := y.top) (Z := NoW)).ts (y1.ts hq (Nat.le_refl _)) (Nat.le_refl _)) h2) fun w s2 z z1 hw => wp_pure ⟨z, y1.then z1, hw⟩

/-- The word `w` is the name `n` in the wide range of the ids. -/
def Kx.Nj (x : Kx V G g0 s) (w : W) (n : Name) : Prop := ∃ j, w = nw j ∧ j < 2 ^ 28 ∧ x.Q.fs.atoms.name j = n

theorem Kx.nj_iff (x : Kx V G g0 s) {w w' : W} {n n' : Name} (h : x.Nj w n) (h' : x.Nj w' n') : w = w' ↔ n = n' := by
  obtain ⟨p, rfl, p1, rfl⟩ := h
  obtain ⟨q, rfl, q1, rfl⟩ := h'
  exact ⟨fun e => by rw [nw_inj (by omega) (by omega) e], fun e => by rw [x.Q.inv.inj.name _ _ e]⟩

set_option maxHeartbeats 2000000 in
/-- **`ix_nodup`**. -/
theorem ixNodup_wp (x : Kx V G g0 s) {p : W} {ns : List Name} (h : ∀ j (hj : j < ns.length), ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ x.Nj w ns[j]) (hn : ns.length < 2 ^ 31) :
    wp (Nm.l_ix_nodup C p (nw ns.length)) (x.Rd fun w => w = if ns.Nodup then 1 else 0) X s := by
  dsimp only [Nm.l_ix_nodup, Nm.s_ix_nodup]
  refine wp_retS (wp_seqS ?_)
  refine wp_count (n := ns.length) (by omega) (fun i vs s1 => i ≤ ns.length ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ vs = [nw i, p, nw ns.length] ∧ ∀ a b (ha : a < ns.length) (hb : b < ns.length), a < i → a < b → ns[a] ≠ ns[b])
    (fun r vs s1 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s1 ⟨_, k1, k2, k3, k4⟩ => wp_pure ⟨?_, k1, k2⟩) (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, rfl, fun a b _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s1 hi ⟨-, k1, k2, rfl, k4⟩
    obtain ⟨w, w1, w2⟩ := h i hi
    refine wp_ev (a := w) (by show ld32 C s1.mem _ = _; rw [k1]; exact w1) (wp_popS (wp_seqS ?_))
    have e1 : nw i + 1 = nw (i + 1) := nw_succ i
    show wp (PM.while _ _ [nw i + 1, w, nw i, p, nw ns.length]) _ _ _
    rw [e1]
    refine wp_count (n := ns.length) (by omega) (fun j vs s2 => i < j ∧ j ≤ ns.length ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ vs = [nw j, w, nw i, p, nw ns.length] ∧ ∀ b (hb : b < ns.length), i < b → b < j → ns[i] ≠ ns[b])
      (fun r vs s1 ⟨_, h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨_, _, m1, m2, m3, m4⟩ => ?_) (i0 := i + 1) ⟨by omega, hi, k1, k2, rfl, fun b hb h1 h2 => absurd h2 (by omega)⟩
    · rintro j vs s2 hj ⟨j1, -, m1, m2, rfl, m4⟩
      obtain ⟨v, v1, v2⟩ := h j hj
      refine wp_ev (a := v) (by show ld32 C s2.mem _ = _; rw [m1]; exact v1) (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_)
      · refine ⟨?_, m1, m2⟩
        rw [ite_eq_right fun hd => ?_]
        exact absurd ((x.nj_iff v2 w2).1 q).symm (List.pairwise_iff_getElem.1 hd i j hi hj j1)
      · refine ⟨by omega, hj, m1, m2, by show _ = [nw (j + 1), _, _, _, _]; rw [← nw_succ]; rfl, fun b hb b1 b2 => ?_⟩
        by_cases e : b = j
        · subst e; exact fun k => q ((x.nj_iff v2 w2).2 k.symm)
        · exact m4 b hb b1 (by omega)
    · subst m3
      refine wp_pure ⟨hi, m1, m2, by show _ = [nw (i + 1), _, _]; rw [← nw_succ]; rfl, fun a b ha hb hai hab => ?_⟩
      by_cases e : a = i
      · subst e; exact m4 b hb hab hb
      · exact k4 a b ha hb (by omega) hab
  · show (1 : W) = _
    rw [ite_eq_left (show ns.Nodup from List.pairwise_iff_getElem.2 fun a b ha hb hab => k4 a b ha hb ha hab)]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.tabs
#print axioms ConPanqueque.Lift.Front.Kx.rapp
#print axioms ConPanqueque.Lift.Front.Kx.apps2
#print axioms ConPanqueque.Lift.Front.ixNodup_wp
