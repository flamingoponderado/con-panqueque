import ConPanqueque.Lift.Trial.InsTy

/-!
# Trial: `ind_inst_ctors`

**`InsQ`**: the memory in the middle of an installation, with the list `D` of the constants stored so far, each with its name's number.
**`inst_type_q`** and **`inst_ctors_wp`**: the formers and the constructors are stored.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt EnvLe absN CtOK CtOK' typeLeaf2 peelN sortOf NR RowOf RowG kindOf)

variable {σ : Type}

/-- **The rows of the constants `D`** say what they are; every other is as it was. -/
structure InsD (fs : State) (ct : CTab) (D : List (Nat × ConstantInfo)) : Prop where
  row : ∀ x ∈ D, RowG fs.atoms fs.nodes x.2 (ct x.1)
  old : ∀ c, c ∉ D.map (·.1) → ct c = fs.ct c

theorem InsD.snoc {fs : State} {ct : CTab} {D : List (Nat × ConstantInfo)} (h : InsD fs ct D) {c : Nat} {ci : ConstantInfo} {E : NM.L2.CEnt} (hc : c ∉ D.map (·.1)) (hE : RowG fs.atoms fs.nodes ci E) :
    InsD fs (updN ct c E) (D ++ [(c, ci)]) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · rw [updN_ne _ _ fun e => hc (List.mem_map.2 ⟨x, hx, e⟩)]; exact h.row x hx
    · obtain rfl := List.mem_singleton.1 hx
      rw [updN_self]; exact hE
  · rw [List.map_append, List.mem_append, not_or] at hk
    rw [updN_ne _ _ fun e => hk.2 (by rw [e]; exact List.mem_singleton.2 rfl)]; exact h.old k hk.1

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {S0 : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 : W → W} {φ : HolFfiState σ} {D : List (Nat × ConstantInfo)} {s : St σ}

/-- **In the middle of an installation**: the constants `D` are stored. -/
def InsQ (C : Ctx) (S0 : SPar) (I : IdMap) (nn : Nat) (fs : State) (m0 : W → W) (φ : HolFfiState σ) (D : List (Nat × ConstantInfo)) (s : St σ) : Prop :=
  SameF φ s.ffi ∧ ∃ S Lp Rl a ct pb rb, InsM C S0 I nn fs m0 s.mem S Lp Rl a ct pb rb ∧ InsD fs ct D

/-- What is known of a constant that is to be stored: its number is new, its type is the node `tn`, its level parameters are the names `xs`. -/
structure NewC (fs : State) (nn : Nat) (c tn : Nat) (xs : List Nat) (ci : ConstantInfo) : Prop where
  lt : c < 2 ^ 27
  pos : c ≠ 0
  new : (fs.ct c).kind = 0
  tnl : tn < nn
  ty : NR fs tn ci.toConstantVal.type
  lps : ci.toConstantVal.levelParams = xs.map fs.atoms.name
  xs28 : ∀ x ∈ xs, x < 2 ^ 28
  len : xs.length < 2 ^ 28

/-- **A former is stored.** -/
theorem inst_type_q (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ e s, X (nm [69, 114, 114]) e s) (h : InsQ C S0 I nn fs m0 φ D s) (hF : InsF C I nn fs m0 φ)
    {i : Nat} (hi : i < 2 ^ 20) {c tn np ni o : Nat} {p : W} {xs cs : List Nat} {eta nz : Bool} {cv : ConstantVal} {caps : IndCaps}
    (hc : NewC fs nn c tn xs (.indInfo cv caps)) (hcD : c ∉ D.map (·.1)) (hcp : eta = caps.eta ∧ nz = caps.neverZero ∧ np = caps.nparams ∧ ni = caps.nIdx ∧ cs.map fs.atoms.name = caps.ctors)
    (r0 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 0) = some (nw c)) (r4 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 4) = some (I.N tn)) (r12 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 12) = some (nw ni))
    (r56 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 56) = some (nw o)) (r60 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 60) = some (nw cs.length))
    (rfl' : ld64 C m0 (294003933184 + nw i <<< (4 : Nat) + 8) = some (capB' eta nz)) (rp : ld64 C m0 292057776192 = some p) (rn : ld64 C m0 292057776200 = some (nw xs.length)) (rnp : ld64 C m0 292057776168 = some (nw np))
    (hcs : ∀ (k : Nat) x, cs[k]? = some x → x < 2 ^ 27 ∧ ∃ j, j < 2 ^ 20 ∧ ld32 C m0 (292326211584 + nw o <<< (2 : Nat) + nw k <<< (2 : Nat)) = some (nw j) ∧ ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 0) = some (nw x))
    (ho : o + cs.length < 2 ^ 28) (hni : np + ni < 2 ^ 32) (hp : ArgsAt C m0 p (xs.map nw)) (p1 : 171798691840 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 335007449088) :
    wp (Nm.l_ind_inst_type C (nw i)) (fun _ s' => InsQ C S0 I nn fs m0 φ (D ++ [(c, .indInfo cv caps)]) s') X s := by
  obtain ⟨hφ, S, Lp, Rl, a, ct, pb, rb, hM, hDD⟩ := h
  refine (inst_type_wp hctx hA hE hM hF hφ hi r0 r4 r12 r56 r60 rfl' rp rn rnp hcs ho hc.lt hc.pos hc.new hc.tnl hni hp hc.xs28 hc.len p1 p2).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨f', S', Lp', Rl', a', pb', k, n, hpi, hM'⟩
  have hnm : a.name = fs.atoms.name := hM.more.ext.name
  refine ⟨f', S', Lp', Rl', a', _, pb', rb, hM', hDD.snoc hcD ?_⟩
  exact { RowOf.mk' (ci := .indInfo cv caps) hF.wf hpi.peel hpi.stop hc.ty rfl (by show xs.map a.name = _; rw [hnm]; exact hc.lps.symm) (by show xs.length = _; rw [hc.lps, List.length_map]) rfl rfl rfl rfl (fun _ _ _ e => nomatch e) with
    ctor := fun _ _ _ _ e => nomatch e
    recr := fun _ _ _ _ _ e => nomatch e
    ind := fun _ _ e => by cases e; exact hcp }

/-! ### The constructors -/

/-- The entry of a constructor. -/
def ctorE (lps : List Name) (nl ty ar : Nat) (res : Option Nat) (np nf ind : Nat) : NM.L2.CEnt := { kind := 5, lps := lps, nlps := nl, ty := ty, arity := ar, res := res, cnp := np, cnf := nf, induct := ind }

/-- **The words of the constructor `j`** of the block: its number is `c`, its type the node `tn`, its level parameters `xs`. -/
structure CtRd (C : Ctx) (I : IdMap) (m0 : W → W) (j c tn nf : Nat) (xs : List Nat) : Prop where
  lt : j < 2 ^ 20
  r0 : ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 0) = some (nw c)
  r4 : ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 4) = some (I.N tn)
  r8 : ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 8) = some (nw nf)
  r20 : ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 20) = some (nw xs.length)
  ps : ∃ o, ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 16) = some (nw o) ∧ o + xs.length < 2 ^ 28 ∧ ArgsAt C m0 (292326211584 + nw o <<< (2 : Nat)) (xs.map nw)
  nf32 : nf < 2 ^ 32

theorem plB {o : Nat} (h : o < 2 ^ 28) : (292326211584 + nw o <<< (2 : Nat) : W).toNat = 292326211584 + 4 * o := by
  have e : (292326211584 : W).toNat = 292326211584 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega

theorem plB2 {o k : Nat} (h : o + k < 2 ^ 28) : (292326211584 + nw o <<< (2 : Nat) + nw k <<< (2 : Nat) : W).toNat = 292326211584 + 4 * o + 4 * k := by
  have z2 : (nw k <<< (2 : Nat) : W).toNat = 4 * k := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, z2, plB (by omega)]; omega

theorem rwN {T : W} (hT : T.toNat < 2 ^ 40) {i : Nat} (hi : i < 2 ^ 20) {o : W} (ho : o.toNat < 64) : (T + nw i <<< (6 : Nat) + o).toNat = T.toNat + 64 * i + o.toNat := rw_at hT hi ho

/-- The pairs that the groups `G` (the constructors' rows of each member, from the member `t` on) give. -/
def ctL (nmC : Nat → Nat) (ciC : Nat → Nat → ConstantInfo) : Nat → List (List Nat) → List (Nat × ConstantInfo)
  | _, [] => []
  | t, g :: G => g.map (fun j => (nmC j, ciC t j)) ++ ctL nmC ciC (t + 1) G

theorem ctL_snoc (nmC : Nat → Nat) (ciC : Nat → Nat → ConstantInfo) (G : List (List Nat)) (g : List Nat) : ∀ t, ctL nmC ciC t (G ++ [g]) = ctL nmC ciC t G ++ g.map fun j => (nmC j, ciC (t + G.length) j) := by
  induction G with
  | nil => intro t; simp [ctL]
  | cons x G ih => intro t; simp only [List.cons_append, ctL, ih, List.append_assoc, List.length_cons]; rw [show t + 1 + G.length = t + (G.length + 1) from by omega]

theorem ctL_app (nmC : Nat → Nat) (ciC : Nat → Nat → ConstantInfo) (G G' : List (List Nat)) : ∀ t, ctL nmC ciC t (G ++ G') = ctL nmC ciC t G ++ ctL nmC ciC (t + G.length) G' := by
  induction G with
  | nil => intro t; simp [ctL]
  | cons x G ih => intro t; simp only [List.cons_append, ctL, ih, List.append_assoc, List.length_cons]; rw [show t + 1 + G.length = t + (G.length + 1) from by omega]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_inst_ctors`**: the constructors of every group are stored. -/
theorem inst_ctors_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ e s, X (nm [69, 114, 114]) e s) (h : InsQ C S0 I nn fs m0 φ D s) (hF : InsF C I nn fs m0 φ)
    {G : List (List Nat)} {np : Nat} {nmT nmC tnC nfC : Nat → Nat} {xsC : Nat → List Nat} {ciC : Nat → Nat → ConstantInfo} (hnt : G.length < 2 ^ 20) (hnp : np < 2 ^ 32)
    (w0 : ld64 C m0 292057776128 = some (nw G.length)) (wp' : ld64 C m0 292057776168 = some (nw np))
    (hG : ∀ (t : Nat) g, G[t]? = some g → nmT t < 2 ^ 27 ∧ ld32 C m0 (292058824704 + nw t <<< (6 : Nat) + 0) = some (nw (nmT t)) ∧ ld32 C m0 (292058824704 + nw t <<< (6 : Nat) + 60) = some (nw g.length) ∧
      ∃ o, ld32 C m0 (292058824704 + nw t <<< (6 : Nat) + 56) = some (nw o) ∧ o + g.length < 2 ^ 28 ∧ ∀ (k : Nat) j, g[k]? = some j → ld32 C m0 (292326211584 + nw o <<< (2 : Nat) + nw k <<< (2 : Nat)) = some (nw j) ∧
        CtRd C I m0 j (nmC j) (tnC j) (nfC j) (xsC j) ∧ NewC fs nn (nmC j) (tnC j) (xsC j) (ciC t j) ∧ ∃ cv, ciC t j = .ctorInfo cv np (nfC j) (fs.atoms.name (nmT t)))
    (hnd : ((D ++ ctL nmC ciC 0 G).map (·.1)).Nodup) :
    wp (Nm.l_ind_inst_ctors C) (fun _ s' => InsQ C S0 I nn fs m0 φ (D ++ ctL nmC ciC 0 G) s') X s := by
  have far : ∀ {D s}, InsQ C S0 I nn fs m0 φ D s → ∀ q : W, 171798691840 ≤ q.toNat → s.mem q = m0 q := fun ⟨_, _, _, _, _, _, _, _, hM, _⟩ q hq => hM.far hq
  have far32 : ∀ {D s}, InsQ C S0 I nn fs m0 φ D s → ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C s.mem b = ld32 C m0 b := fun ⟨_, _, _, _, _, _, _, _, hM, _⟩ b b4 hq => hM.far32 b4 hq
  show wp (Nm.s_ind_inst_ctors C).1 _ _ _
  dsimp only [Nm.s_ind_inst_ctors]
  refine wp_ev ((ld64_congr' (far h _ (by decide))).trans w0) (wp_retS ?_)
  refine wp_seqI (fun vs s' => InsQ C S0 I nn fs m0 φ (D ++ ctL nmC ciC 0 G) s') ?_ fun _ _ q => wp_pure q
  refine wp_while (fun vs s' => ∃ t, t ≤ G.length ∧ vs = [nw t, nw G.length] ∧ InsQ C S0 I nn fs m0 φ (D ++ ctL nmC ciC 0 (G.take t)) s') ?_ ⟨0, Nat.zero_le _, rfl, by simpa [ctL] using h⟩
  rintro vs s1 ⟨t, htl, rfl, h1⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ t < G.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
    obtain rfl : t = G.length := by omega
    rw [List.take_length] at h1; exact h1
  have tl : t < G.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
  obtain ⟨n27, g0, g60, o, g56, ho, hg⟩ := hG t G[t] (List.getElem?_eq_getElem tl)
  have tk : G.take (t + 1) = G.take t ++ [G[t]] := List.take_succ_eq_append_getElem tl
  have hsplit : ctL nmC ciC 0 G = ctL nmC ciC 0 (G.take t) ++ (G[t].map (fun j => (nmC j, ciC t j)) ++ ctL nmC ciC (t + 1) (G.drop (t + 1))) := by
    have e1 : G = G.take t ++ (G[t] :: G.drop (t + 1)) := by rw [← List.drop_eq_getElem_cons tl, List.take_append_drop]
    have e2 : (G.take t).length = t := by rw [List.length_take]; omega
    conv => lhs; rw [e1, ctL_app, e2, Nat.zero_add]
    rfl
  generalize hgq : G[t] = gr at *
  have t20 : t < 2 ^ 20 := by omega
  have at4 : ∀ {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → (292058824704 + nw t <<< (6 : Nat) + o : W).toNat % 4 = 0 ∧ 171798691840 ≤ (292058824704 + nw t <<< (6 : Nat) + o : W).toNat := fun {o} h1 h2 => by
    have := rwN (T := 292058824704) (by decide) t20 h1; rw [show (292058824704 : W).toNat = 292058824704 from rfl] at this; omega
  refine wp_ev ((far32 h1 _ (at4 (by decide) (by decide)).1 (at4 (by decide) (by decide)).2).trans g56) (wp_ev ((far32 h1 _ (at4 (by decide) (by decide)).1 (at4 (by decide) (by decide)).2).trans g60) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [nw gr.length, nw gr.length, 292326211584 + nw o <<< (2 : Nat), nw t, nw G.length] ∧ InsQ C S0 I nn fs m0 φ (D ++ ctL nmC ciC 0 (G.take (t + 1))) s') ?_ ?_
  rotate_left
  · rintro _ s2 ⟨rfl, h2⟩
    refine wp_pure (show ∃ _, _ from ⟨t + 1, tl, ?_, h2⟩)
    simp only [List.tail, List.set_cons_succ, List.set_cons_zero, List.getD_cons_zero, List.getD_cons_succ]; rw [nwPl1]
  refine wp_while (fun vs s' => ∃ k, k ≤ gr.length ∧ vs = [nw k, nw gr.length, 292326211584 + nw o <<< (2 : Nat), nw t, nw G.length] ∧
    InsQ C S0 I nn fs m0 φ (D ++ (ctL nmC ciC 0 (G.take t) ++ (gr.take k).map fun j => (nmC j, ciC t j))) s') ?_ ⟨0, Nat.zero_le _, rfl, (show InsQ C S0 I nn fs m0 φ (D ++ (ctL nmC ciC 0 (G.take t) ++ (gr.take 0).map fun j => (nmC j, ciC t j))) s1 from by simpa using h1)⟩
  rintro vs s2 ⟨k, hkl, rfl, h2⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ k < gr.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
    obtain rfl : k = gr.length := by omega
    rw [List.take_length] at h2
    refine ⟨rfl, ?_⟩
    rw [tk, ctL_snoc, show (G.take t).length = t from by rw [List.length_take]; omega, Nat.zero_add]; exact h2
  have kl : k < gr.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
  obtain ⟨p1, R, hN, cv, hci⟩ := hg k gr[k] (List.getElem?_eq_getElem kl)
  generalize hjq : gr[k] = j at *
  obtain ⟨op, q16, qo, qa⟩ := R.ps
  have jt4 : ∀ {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → (292066164736 + nw j <<< (6 : Nat) + o : W).toNat % 4 = 0 ∧ 171798691840 ≤ (292066164736 + nw j <<< (6 : Nat) + o : W).toNat := fun {o} h1 h2 => by
    have := rwN (T := 292066164736) (by decide) R.lt h1; rw [show (292066164736 : W).toNat = 292066164736 from rfl] at this; omega
  have rj : ∀ {D s} (_ : InsQ C S0 I nn fs m0 φ D s) {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → ld32 C s.mem (292066164736 + nw j <<< (6 : Nat) + o) = ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + o) := fun {_ _} h {o} a1 a2 =>
    far32 h _ (jt4 a1 a2).1 (jt4 a1 a2).2
  have pk := plB2 (o := o) (k := k) (by omega)
  have po := plB (o := op) (by omega)
  refine wp_ev ((far32 h2 _ (by omega) (by omega)).trans p1) (wp_ev ((rj h2 (by decide) (by decide)).trans R.r0) (wp_ev ((rj h2 (by decide) (by decide)).trans R.r4) (wp_ev ((rj h2 (by decide) (by decide)).trans q16)
    (wp_ev ((rj h2 (by decide) (by decide)).trans R.r20) (wp_popS ?_)))))
  obtain ⟨hφ, S, Lp, Rl, a, ct, pb, rb, hM, hDD⟩ := id h2
  have hnm : a.name = fs.atoms.name := hM.more.ext.name
  refine wp_seqI (fun vs s' => vs = [nw (nmC j), nw j, nw k, nw gr.length, 292326211584 + nw o <<< (2 : Nat), nw t, nw G.length] ∧ SameF φ s'.ffi ∧ ∃ i pl k n a', InstQ C S { fs with atoms := a } I s2.mem (nmC j) 5 0 0 (tnC j) (xsC j) i pl k n a' s'.mem)
    (wp_call ((InsM.fe_inst (s := s2.dec.dec) (kd := 5) (fl := 0) hA hE hM hF hφ hN.lt (by decide) (by decide) hN.tnl (qa.mvF (by omega) (by rw [List.length_map]; omega) fun q hq => hM.far hq) hN.xs28 hN.len (by omega) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)) ?_
  · rintro _ s' q; exact wp_pure (X := X) ⟨rfl, q⟩
  rintro _ s3 ⟨rfl, f3, i, pl, kk, n, a', hq⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have iB := hq.lt
  have i0 := rowA_nat iB
  have ff : ∀ q : W, 171798691840 ≤ q.toNat → s3.mem q = m0 q := fun q q1 =>
    (hq.out q (by omega) (by omega) (by omega) (fun x => by have := llnm x; omega) (by omega)).trans (hM.far q1)
  have cg : ∀ q : W, q.toNat = 68719476816 ∨ q.toNat = 68719476824 → s3.mem q = s2.mem q := fun q q1 => hq.out q (by omega) (by omega) (by omega) (fun x => by have := llnm x; omega) (by omega)
  refine wp_call ((c_row_wp hctx (s := s3.dec) (c := nw (nmC j)) (w := nw i) hq.own fun e => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun w s4 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
  have e1 : s4.mem = s3.mem := e1
  have e2 : s4.ffi = s3.ffi := e2
  obtain rfl : w = rowA i := e3
  have fr3 : ∀ {m4 : W → W} {P}, RowWr C s3.mem m4 (rowA i) 128 P → ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C m4 b = ld32 C m0 b := fun R b b4 q1 =>
    have := align8_toNat b
    ld32_congr b4 ((R.out _ (by omega)).trans (ff _ (by omega)))
  have R0 : RowWr C s3.mem s4.mem (rowA i) 128 [] := by rw [e1]; exact .start
  refine wp_ev (((ld64_congr' (by rw [e1]; exact ff _ (by decide)))).trans wp') ?_
  obtain ⟨m4, w4, R4⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 36 (nw np) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m4) w4 (wp_ev ((fr3 R4 _ (jt4 (by decide) (by decide)).1 (jt4 (by decide) (by decide)).2).trans R.r8) ?_)
  have nf32 := R.nf32
  obtain ⟨m5, w5, R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 40 (nw (nfC j)) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m5) w5 (wp_ev ((fr3 R5 _ (at4 (by decide) (by decide)).1 (at4 (by decide) (by decide)).2).trans g0) ?_)
  obtain ⟨m6, w6, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 44 (nw (nmT t)) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m6) w6 (wp_pure (show ∃ _, _ from ⟨k + 1, kl, by simp only [List.tail, List.set_cons_succ, List.set_cons_zero]; rw [nwPl1], ?_⟩))
  have hpi : PiEnd fs (tnC j) kk n := ⟨by rw [← peelN_nodes (s := fs) (t := { fs with atoms := a }) rfl]; exact hq.pi.peel, hq.pi.stop, hq.pi.le⟩
  have hM' := hM.words hA hF (r := 0) (E := ctorE ((xsC j).map a.name) (xsC j).length (tnC j) kk (sortOf fs n) np (nfC j) (nmT t)) (pb' := pb) (rb' := rb) hN.lt hN.new hq (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) R6 (by simp) rfl
    (by decide : 5 < 256) (by decide : 5 ≠ 0) (by decide : 5 ≠ 2) rfl rfl rfl rfl rfl rfl (by decide) ⟨fun _ => rfl, fun _ => by decide⟩
    ⟨fun _ => ⟨hnp, nf32, n27, (R6.rd (36, nw np) (by simp)).1, (R6.rd (40, nw (nfC j)) (by simp)).1, (R6.rd (44, nw (nmT t)) (by simp)).1⟩, fun e => absurd (show (5 : Nat) = 4 from e) (by decide), fun e => absurd (show (5 : Nat) = 6 from e) (by decide)⟩ hN.len hN.tnl
    ⟨fun e => absurd (show (5 : Nat) = 4 from e) (by decide), fun e => absurd rfl e, fun e => absurd (show (5 : Nat) = 6 from e) (by decide)⟩ (Nat.le_refl _) hM.pbl ((ld64_congr' (cg _ (.inl rfl))).trans hM.cxn) (Nat.le_refl _) hM.rbl ((ld64_congr' (cg _ (.inr rfl))).trans hM.rln)
    (fun e => absurd (show (5 : Nat) = 6 from e) (by decide)) S.fe
  have htk : gr.take (k + 1) = gr.take k ++ [j] := by rw [List.take_succ_eq_append_getElem kl, hjq]
  have hcD : nmC j ∉ (D ++ (ctL nmC ciC 0 (G.take t) ++ (gr.take k).map fun j => (nmC j, ciC t j))).map (·.1) := fun hm => by
    have e3 : gr.map (fun j => (nmC j, ciC t j)) = (gr.take k).map (fun j => (nmC j, ciC t j)) ++ ((nmC j, ciC t j) :: (gr.drop (k + 1)).map fun j => (nmC j, ciC t j)) := by
      conv => lhs; rw [← List.take_append_drop k gr, List.drop_eq_getElem_cons kl, hjq]
      rw [List.map_append]; rfl
    have e4 : D ++ ctL nmC ciC 0 G = (D ++ (ctL nmC ciC 0 (G.take t) ++ (gr.take k).map fun j => (nmC j, ciC t j))) ++ ((nmC j, ciC t j) :: ((gr.drop (k + 1)).map (fun j => (nmC j, ciC t j)) ++ ctL nmC ciC (t + 1) (G.drop (t + 1)))) := by
      rw [hsplit, e3]; simp only [List.append_assoc, List.cons_append]
    rw [e4, List.map_append] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_cons_self ..) rfl
  refine ⟨by show SameF φ s4.ffi; rw [e2]; exact f3, _, _, _, a', _, pb, rb, hM', ?_⟩
  rw [htk, List.map_append, ← List.append_assoc (ctL _ _ _ _), ← List.append_assoc D]
  refine hDD.snoc hcD ?_
  have hty := hN.ty; have hlps := hN.lps
  rw [hci] at hty hlps ⊢
  exact { RowOf.mk' (ci := .ctorInfo cv np (nfC j) (fs.atoms.name (nmT t))) hF.wf hpi.peel hpi.stop hty rfl (by show (xsC j).map a.name = _; rw [hnm]; exact hlps.symm) (by show (xsC j).length = _; rw [hlps, List.length_map]) rfl rfl rfl rfl (fun _ _ _ e => nomatch e) with
    ctor := fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩
    recr := fun _ _ _ _ _ e => nomatch e
    ind := fun _ _ e => nomatch e }
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.inst_type_q
#print axioms ConPanqueque.Lift.Front.inst_ctors_wp
