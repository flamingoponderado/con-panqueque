import ConPanqueque.NM.L2.Subst
import ConPanqueque.NM.Step

/-!
# NM/L2/Beta: the β step on the flat stores

* `frMake env n pend`: the frame of node `n` under `env` extended with the bindings `pend`
  (outermost first), interned: `fr_for` (`pend = []`), `fr_open` (one binding), `fr_make_n`.
  In L2a a frame row is the list of its slots, so the three are one function; that the
  Pancake's three constructions build this row is the packing layer's statement.
* `betaTarget2`: how many further binders one step opens (`apply_all`'s loop over nested λ
  nodes, stopped by the overflow bit of the body's mask), on node ids.
* `betaStep2`: one round of `apply_all` at a λ-closure: the frame of the body reached, then
  `eval`.  `betaStep2_sim`: it is L1's `betaStep` on the abstractions.
-/

namespace NM.L2
open ConLeche

/-- The frame of node `n` under `env` extended with `pend` (outermost first), interned. -/
def frMake (env n : Nat) (pend : List Nat) : M Nat := fun s =>
  match s.nodes[n]?, s.frames[env]? with
  | some e, some fr =>
    internF ⟨if e.lp then fr.inst else 0, trimGoI e.mask 0 (pend.reverse ++ fr.slots)⟩ s
  | _, _ => .error .internal

theorem frMake_c {s s1 : State} {env n f : Nat} {pend : List Nat}
    (h : frMake env n pend s = .ok (f, s1)) : s1.c = s.c := by
  unfold frMake at h
  split at h
  · exact internF_c h
  · exact nomatch h

theorem frMake_atoms {s s1 : State} {env n f : Nat} {pend : List Nat}
    (h : frMake env n pend s = .ok (f, s1)) : s1.atoms = s.atoms := by
  unfold frMake at h
  split at h
  · exact internF_atoms h
  · exact nomatch h

theorem frMake_spec {s s1 : State} {env n f : Nat} {pend : List Nat} {e : NEnt} {fr0 : FRec}
    (hwf : s.WF) (he : s.nodes[n]? = some e) (hfr : s.frames[env]? = some fr0)
    (hp : ∀ x ∈ pend, x < s.vals.size) (h : frMake env n pend s = .ok (f, s1)) :
    s.Le s1 ∧ s1.WF ∧ (∃ fr', s1.frames[f]? = some fr') ∧ s1.vals = s.vals ∧
      absF s1 f = trimFor (absN s.atoms s.nodes n)
        ⟨(absF s env).inst, (pend.map (absV s)).reverse ++ (absF s env).slots⟩ := by
  unfold frMake at h
  simp only [he, hfr] at h
  have h0 : 0 < s.vals.size := lt_of_get hwf.v0
  have hin : (if e.lp = true then fr0.inst else 0) < s.atoms.nin := by
    split
    · exact (hwf.frames env fr0 hfr).1
    · exact hwf.atoms.nin
  have hall : ∀ x ∈ pend.reverse ++ fr0.slots, x < s.vals.size := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hp x (List.mem_reverse.mp hx)
    · exact (hwf.frames env fr0 hfr).2 x hx
  obtain ⟨hle, hwf1, hf, hat, -, hv⟩ := internF_spec hwf hin (fun x hx => by
    rcases trimGoI_mem hx with rfl | hx
    · exact h0
    · exact hall x hx) (trimGoI_noTrail _ _ _) h
  refine ⟨hle, hwf1, ⟨_, hf⟩, hv, ?_⟩
  have hmap : (trimGoI e.mask 0 (pend.reverse ++ fr0.slots)).map (absV s1) =
      trimGo e.mask 0 ((pend.reverse ++ fr0.slots).map (absV s)) := by
    rw [trimGoI_map hwf1.absV_zero _ 0 fun x hx hx0 =>
      hwf1.absV_ne_dummy (Nat.pos_of_ne_zero hx0) (hle.vlt (hall x hx))]
    rw [List.map_congr_left fun x hx => absV_le' hwf hle (hall x hx)]
  rw [absF_of hf, absF_of hfr, hat]
  unfold trimFor
  simp only [hmap, List.map_append, List.map_reverse]
  rw [← hwf.nodes.mask n e he, ← hwf.nodes.lp n e he]
  cases e.lp <;> simp [hwf.atoms.inst0]

/-- `peelLams` on node ids. -/
def peelLams2 (s : State) : Nat → Nat → Nat × Nat
  | n + 1, b =>
    match s.nodes[b]? with
    | some e =>
      match e.row with
      | .lam _ b' => ((peelLams2 s n b').1 + 1, (peelLams2 s n b').2)
      | _ => (0, b)
    | none => (0, b)
  | 0, b => (0, b)

theorem peelLams_zero (e : Expr) : peelLams 0 e = (0, e) := by cases e <;> rfl

theorem peelLams2_spec {s : State} (hok : NodesOK s.atoms s.nodes) : ∀ (n b : Nat),
    b < s.nodes.size → (peelLams2 s n b).2 < s.nodes.size ∧
      peelLams n (absN s.atoms s.nodes b) =
        ((peelLams2 s n b).1, absN s.atoms s.nodes (peelLams2 s n b).2)
  | 0, b, hb => ⟨hb, peelLams_zero _⟩
  | n + 1, b, hb => by
    obtain ⟨e, he⟩ := get_of_lt hb
    have hE := absN_eq (a := s.atoms) (hok.kids b e he) he
    rw [peelLams2]
    simp only [he]
    cases hrow : e.row with
    | lam ty b' =>
      have hb' : b' < s.nodes.size :=
        Nat.lt_trans (hok.kids b e he b' (by rw [hrow]; simp [NRec.kids])) hb
      obtain ⟨h1, h2⟩ := peelLams2_spec hok n b' hb'
      refine ⟨h1, ?_⟩
      rw [hE, hrow]
      simp only [absNRow, peelLams, h2]
    | _ => exact ⟨hb, by rw [hE, hrow]; rfl⟩

/-- `betaTarget` on node ids: the body is not entered when its mask has the overflow bit. -/
def betaTarget2 (s : State) (b nrest : Nat) : Nat × Nat :=
  let p := peelLams2 s nrest b
  let ovf := match s.nodes[p.2]? with
    | some e => e.mask.ovf
    | none => false
  if p.1 ≠ 0 ∧ ovf = true then (0, b) else p

theorem betaTarget2_spec {s : State} (hok : NodesOK s.atoms s.nodes) {b : Nat} (n : Nat)
    (hb : b < s.nodes.size) : (betaTarget2 s b n).2 < s.nodes.size ∧
      betaTarget (absN s.atoms s.nodes b) n =
        ((betaTarget2 s b n).1, absN s.atoms s.nodes (betaTarget2 s b n).2) := by
  obtain ⟨h1, h2⟩ := peelLams2_spec hok n b hb
  obtain ⟨e, he⟩ := get_of_lt h1
  unfold betaTarget betaTarget2
  simp only [h2, he, hok.mask _ e he]
  split
  · exact ⟨hb, rfl⟩
  · exact ⟨h1, rfl⟩

/-- **One round of `apply_all` at a λ-closure** `f` on the arguments `a :: rest`: the value of
the body reached and the arguments left. -/
def betaStep2 (ops : AtomOps) (k f a : Nat) (rest : List Nat) : M (Nat × List Nat) := fun s =>
  match s.vals[f]? with
  | some (.lam n fr) =>
    match s.nodes[n]? with
    | some e =>
      match e.row with
      | .lam _ b => do
        let t := betaTarget2 s b rest.length
        let (fid, s1) ← frMake fr t.2 (a :: rest.take t.1) s
        let (v, s2) ← eval ops true k t.2 fid s1
        pure ((v, rest.drop t.1), s2)
      | _ => .error .internal
    | none => .error .internal
  | _ => .error .internal

/-- **β on the flat stores is L1's `betaStep`.** -/
theorem betaStep2_sim {ops : AtomOps} (hops : ops.OK) {k f a n fr v : Nat}
    {rest rest' : List Nat} {s s' : State} (hwf : s.WF) (hc : s.COK)
    (hf : s.vals[f]? = some (.lam n fr)) (ha : a < s.vals.size)
    (hrest : ∀ x ∈ rest, x < s.vals.size)
    (h : betaStep2 ops k f a rest s = .ok ((v, rest'), s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (0 < v ∧ v < s'.vals.size) ∧
      ∃ ty b inst slots, absV s f = .lam ty b inst slots ∧
        betaStep b inst slots (absV s a) (rest.map (absV s)) =
          some (absV s' v, rest'.map (absV s)) ∧
        Fr ops true s s' (orgsBeta (absV s f) (absV s a) (rest.map (absV s))) := by
  have hok := hwf.rows f _ hf
  obtain ⟨⟨e, tn, bn, he, hrow⟩, fr0, hfr, -⟩ := hok
  have hkids := hwf.nodes.kids n e he
  have hN : absN s.atoms s.nodes n =
      .lam (absN s.atoms s.nodes tn) (absN s.atoms s.nodes bn) := by
    rw [absN_eq hkids he, hrow]; rfl
  have hbn : bn < s.nodes.size :=
    Nat.lt_trans (hkids bn (by rw [hrow]; simp [NRec.kids])) (lt_of_get he)
  unfold betaStep2 at h
  simp only [hf, he, hrow] at h
  obtain ⟨ht1, ht2⟩ := betaTarget2_spec hwf.nodes rest.length hbn
  generalize betaTarget2 s bn rest.length = t at h ht1 ht2
  obtain ⟨⟨fid, s1⟩, h1, h⟩ := ebind_ok.mp h
  obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
  obtain ⟨et, het⟩ := get_of_lt ht1
  obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, -, hF⟩ := frMake_spec hwf het hfr (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hrest x (List.mem_of_mem_take hx)) h1
  obtain ⟨hle2, hwf2, hc2, hv0, hv, hev, hfr2⟩ :=
    eval_sim hops hwf1 (hc.mono hwf hle1 (frMake_c h1)) hf' h2
  dsimp only at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  refine ⟨hle1.trans hle2, hwf2, hc2, ⟨hv0, hv⟩, absN s.atoms s.nodes tn,
    absN s.atoms s.nodes bn, s.atoms.inst fr0.inst, fr0.slots.map (absV s), ?_, ?_, ?_⟩
  · rw [hwf.absV_eq hf]
    simp only [absRow, hN, absEnv_of hfr]
  · unfold betaStep
    rw [List.length_map, ht2]
    rw [absN_le hwf hle1 ht1, hF, absF_of hfr] at hev
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.map_take, List.map_drop] at hev ⊢
    rw [hev]
    rfl
  · have hA : absV s f = .lam (absN s.atoms s.nodes tn) (absN s.atoms s.nodes bn)
        (s.atoms.inst fr0.inst) (fr0.slots.map (absV s)) := by
      rw [hwf.absV_eq hf]
      simp only [absRow, hN, absEnv_of hfr]
    rw [hA]
    unfold orgsBeta
    dsimp only
    rw [List.length_map, ht2]
    rw [absN_le hwf hle1 ht1, hF, absF_of hfr] at hfr2
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.map_take] at hfr2 ⊢
    exact (Fr.of_c hle1 (frMake_atoms h1) (frMake_c h1)).trans0 hfr2

/-- The arguments left by a β step are among the arguments given. -/
theorem betaStep2_rest {ops : AtomOps} {k f a v : Nat} {rest rest' : List Nat} {s s' : State}
    (h : betaStep2 ops k f a rest s = .ok ((v, rest'), s')) : ∀ x ∈ rest', x ∈ rest := by
  unfold betaStep2 at h
  split at h
  · split at h
    · split at h
      · obtain ⟨⟨fid, s1⟩, -, h⟩ := ebind_ok.mp h
        obtain ⟨⟨w, s2⟩, -, h⟩ := ebind_ok.mp h
        dsimp only at h
        obtain ⟨⟨-, rfl⟩, -⟩ := Prod.mk.inj (Except.ok.inj h)
        exact fun x hx => List.mem_of_mem_drop hx
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

end NM.L2

#print axioms NM.L2.betaStep2_sim
