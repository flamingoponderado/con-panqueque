import ConPanqueque.Start.MainPool

/-! # The pool's verdict

`main_pool`: one process of the emitted pool program (`mainBodyPool`: the proved one with every `hang` a call
to `die` and the constant scopes narrowed, as for `mainBody3`), read off its trace: the input, the pin file,
the spawn event and the claim answers, as bytes (`SpawnAt`, `ClaimAt`).

`main_pipeline_pool`: **every process accepting, under the pool's assumption `ParallelAll`, is con-leche's
pure fold accepting the input prepared with its built-in prelude** — the conclusion of
`main_pipeline_prelude`.

`ParallelAll` is what the C harness (`pancake/ffi_checker.c`) claims about the processes it runs: all of them
read the same input and the same pin file, and every position below the record count a spawn event announces
is claimed (answer `1`, every earlier answer `0` or `1`) by one of them.  It is the shape of con-ron's
`ParallelAll` (`proof/ConRon/Capstone.lean`): position lists, one per worker, covering every record, each
increasing (here: a worker asks for its positions in order), each accepted (here: `hret`).  Nothing is
assumed about a position being claimed only once. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Code ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Start

open ConPanqueque.Front ConPanqueque.Scan

variable {σ : Type}

set_option maxRecDepth 100000

/-! ## The answers, as bytes -/

/-- The bytes an FFI event's call returned. -/
def ffiAnswer (e : HolIoEvent) : List (BitVec 8) := e.bytes.map Prod.snd

/-- **Position `k`'s claim answer `a`** in a trace: a `claim` event whose first returned word is `a` and whose
second is `k` (little-endian). -/
def ClaimAt (tr : List HolIoEvent) (k a : Nat) : Prop :=
  ∃ e ∈ tr, e.name = .extCall fClaim ∧ leNat ((ffiAnswer e).take 8) = a ∧ leNat (((ffiAnswer e).drop 8).take 8) = k

/-- **A spawn event announcing `n` records** in a trace. -/
def SpawnAt (tr : List HolIoEvent) (n : Nat) : Prop :=
  ∃ e ∈ tr, e.name = .extCall fSpawn ∧ leNat ((ffiAnswer e).take 8) = n

theorem header_value2 (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat) (hal : A0.toNat % 8 = 0)
    (nb : List (BitVec 8)) (h16 : 16 ≤ nb.length) (hr : j0 + (nb.length + 7) / 8 ≤ H.length)
    (hov : A0.toNat + nb.length < 2 ^ 64) :
    ((writeH H A0 j0 0 nb)[j0 + 1]?.getD 0).toNat = leNat ((nb.drop 8).take 8) := by
  apply digits_eq
  · have := ((writeH H A0 j0 0 nb)[j0 + 1]?.getD 0).isLt
    simp only [List.length_take, List.length_drop, show min 8 (nb.length - 8) = 8 by omega]; exact this
  · intro k hk
    simp only [List.length_take, List.length_drop, show min 8 (nb.length - 8) = 8 by omega] at hk
    have hb := writeH_byte H A0 j0 hal nb 0 (8 + k) (by omega) (by omega)
    rw [show (8 + k) / 8 = 1 by omega, show (8 + k) % 8 = k by omega, ite_eq_left ⟨by omega, by omega⟩,
      Nat.sub_zero] at hb
    rw [List.getElem?_take, ite_eq_left hk, List.getElem?_drop, show 8 + k = 8 + k from rfl]
    exact hb

theorem claimAt_of {tr : List HolIoEvent} {k a : Nat} (h : ClaimEv tr false k a) : ClaimAt tr k a := by
  obtain ⟨nb, bs, hnb, hbs, he, H, A0, j0, hal, hov, hj, ha, hk⟩ := h
  refine ⟨_, he, rfl, ?_, ?_⟩
  · have e : ffiAnswer ⟨.extCall fClaim, [], bs.zip nb⟩ = nb := List.map_snd_zip (by omega)
    rw [e, ← ha, writeHB_false]
    exact (header_value H A0 j0 hal nb (by omega) (by omega) (by omega)).symm
  · have e : ffiAnswer ⟨.extCall fClaim, [], bs.zip nb⟩ = nb := List.map_snd_zip (by omega)
    rw [e, ← hk, writeHB_false]
    exact (header_value2 H A0 j0 hal nb (by omega) (by omega) (by omega)).symm

theorem spawnAt_of {tr : List HolIoEvent} {n : Nat} (h : SpawnEv tr false n) : SpawnAt tr n := by
  obtain ⟨nb, bs, hnb, hbs, he, H, A0, j0, hal, hov, hj, hn⟩ := h
  refine ⟨_, he, rfl, ?_⟩
  have e : ffiAnswer ⟨.extCall fSpawn, [], bs.zip nb⟩ = nb := List.map_snd_zip (by omega)
  rw [e, ← hn, writeHB_false]
  exact (header_value H A0 j0 hal nb (by omega) (by omega) (by omega)).symm

/-- **One process's work, read off its trace**: con-leche's parses, the spawn event announcing the prepared
stream's length, and claim answers `as` that are `ProcOK`, the walk reaching every position unless it
stopped. -/
def PoolTrace (nb nbP : List (BitVec 8)) (tr : List HolIoEvent) : Prop :=
  ∃ rc, ConLeche.Frontend.parseBytes (inputOf nb (leNat (nb.take 8))) = .ok rc ∧
  ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
  ∃ rP pins, ConLeche.Frontend.parseBytes (inputOf nbP (leNat (nbP.take 8))) = .ok rP ∧
    ConPanqueque.Prelude.decodePins rP.decls.toList = some pins ∧
    SpawnAt tr (ConLeche.Frontend.preparePrelude pre rc.decls).toList.length ∧
    ∃ as : List Nat, (∀ k (hk : k < as.length), ClaimAt tr k as[k]) ∧
      (∀ k, k < (ConLeche.Frontend.preparePrelude pre rc.decls).toList.length → k < as.length ∨
        ∃ j < k, ∃ hj : j < as.length, as[j] ≠ 0 ∧ as[j] ≠ 1) ∧
      ConPanqueque.Bridge.ProcOK pins (ConLeche.Frontend.preparePrelude pre rc.decls).toList as

theorem poolTrace_of {nb nbP : List (BitVec 8)} {st : PState σ} (hbe : st.be = false) (h : PoolV nb nbP st) :
    PoolTrace nb nbP st.ffi.ioEvents := by
  obtain ⟨rc, hrc, pre, hpre, rP, pins, hrP, hps, hsp, as, ha, hd, hpk⟩ := h
  rw [hbe] at hsp ha
  exact ⟨rc, hrc, pre, hpre, rP, pins, hrP, hps, spawnAt_of hsp, as, fun k hk => claimAt_of (ha k hk), hd, hpk⟩

/-- **One process's conclusion**, read off its trace: the input's and the pin file's reads, and its work. -/
def ProcConcl (tr : List HolIoEvent) : Prop :=
  ∃ nb bs : List (BitVec 8), nb.length = 8 * (Lw - LwP) ∧ bs.length = nb.length ∧
    ⟨.extCall fRead, [], bs.zip nb⟩ ∈ tr ∧
    ∃ nbP bsP : List (BitVec 8), nbP.length = 8 * LwP ∧ bsP.length = nbP.length ∧
      ⟨.extCall fReadPins, [], bsP.zip nbP⟩ ∈ tr ∧ PoolTrace nb nbP tr

theorem main_pool_P' (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBodyPoolP).1 = some (.returned (.val (.word w)))) :
    ProcConcl (evaluateHOLFiniteState t mainBodyPoolP).2.ffi.ioEvents := by
  obtain ⟨nb, bs, hl, hbl, hev, nbP, bsP, hlP, hblP, hevP, hv⟩ := main_pool_P ra hbits t hm hg hbe w hret
  exact ⟨nb, bs, hl, hbl, hev, nbP, bsP, hlP, hblP, hevP,
    poolTrace_of (by rw [eval_be' _ t]; exact hbe) hv⟩

/-! ## The emitted pool program -/

/-- The pool program with the failure exits replaced (`dieT`, as `mainBody3D`). -/
def mainBodyPoolD : ProgHOL 64 := dieT mainBodyPoolP

/-- The pool program, as emitted (`scripts/EmitPool.lean`), with the sequential program's code table `codeT`. -/
def mainBodyPool : ProgHOL 64 := narrowT mainBodyPoolD

theorem main_pool_D (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeD) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBodyPoolD).1 = some (.returned (.val (.word w)))) :
    ProcConcl (evaluateHOLFiniteState t mainBodyPoolD).2.ffi.ioEvents := by
  let t0 : PState σ := { t with code := codeTP }
  have ht : t = { t0 with code := codeD } := by
    obtain ⟨c, _⟩ := hg
    cases t; simp only at c; subst c; rfl
  have hg0 : InitGlobals t0 codeTP := by
    obtain ⟨_, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩ := hg
    exact ⟨rfl, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩
  have hsim := dieT_sim t0 (c' := codeD) codeRel_D mainBodyPoolP
  rw [← ht] at hsim
  unfold mainBodyPoolD at hret ⊢
  rcases hsim with hs | he
  · exact absurd hret (stop_ne_returned hs _)
  rw [he] at hret ⊢
  exact main_pool_P' ra hbits t0 ⟨hm.zero⟩ hg0 hbe w hret

/-- **One process of the emitted pool program**: if its `main` returns, its trace carries the input's and the pin
file's reads and its work (`ProcConcl`). -/
theorem main_pool (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeT) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBodyPool).1 = some (.returned (.val (.word w)))) :
    ProcConcl (evaluateHOLFiniteState t mainBodyPool).2.ffi.ioEvents := by
  let t1 : PState σ := { t with code := codeD }
  have ht : t = { t1 with code := codeT } := by
    obtain ⟨c, _⟩ := hg
    cases t; simp only at c; subst c; rfl
  have hg1 : InitGlobals t1 codeD := by
    obtain ⟨_, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩ := hg
    exact ⟨rfl, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩
  obtain ⟨h1, h2⟩ := narrowT_sim t1 (c' := codeT) nCode_T mainBodyPoolD
  rw [← ht] at h1 h2
  unfold mainBodyPool at hret ⊢
  rw [h1] at hret
  rw [h2]
  exact main_pool_D ra hbits t1 ⟨hm.zero⟩ hg1 hbe w hret

/-! ## The pool -/

/-- A process's trace: the emitted pool program's run from its start state. -/
noncomputable def poolTrace (t : PState σ) : List HolIoEvent := (evaluateHOLFiniteState t mainBodyPool).2.ffi.ioEvents

/-- **The pool's assumption** — what the C harness claims about the processes it ran: one input and one pin file
(every `read` event of every process returned the same bytes, likewise every `readpins` event), and every
position below the count a `spawn` event announces is claimed by some process (its answers there are all `1`,
and before it all `0` or `1`).  The shape of con-ron's `ParallelAll`: position lists (a process's positions
answered `1`), one per process, covering every record, each increasing, each accepted. -/
def ParallelAll (procs : List (PState σ)) : Prop :=
  (∀ t ∈ procs, ∀ t' ∈ procs, ∀ e ∈ poolTrace t, ∀ e' ∈ poolTrace t', e.name = .extCall fRead →
    e'.name = .extCall fRead → ffiAnswer e = ffiAnswer e') ∧
  (∀ t ∈ procs, ∀ t' ∈ procs, ∀ e ∈ poolTrace t, ∀ e' ∈ poolTrace t', e.name = .extCall fReadPins →
    e'.name = .extCall fReadPins → ffiAnswer e = ffiAnswer e') ∧
  (∀ t ∈ procs, ∀ n, SpawnAt (poolTrace t) n → ∀ k < n, ∃ t' ∈ procs,
    (∀ a, ClaimAt (poolTrace t') k a → a = 1) ∧ ∀ j < k, ∀ a, ClaimAt (poolTrace t') j a → a = 0 ∨ a = 1)

theorem ffiAnswer_zip {n : HolFfiName} {bs nb : List (BitVec 8)} (h : bs.length = nb.length) :
    ffiAnswer ⟨n, [], bs.zip nb⟩ = nb := List.map_snd_zip (by omega)

/-- **The pool's verdict: con-leche's fold accepts what every process of the pool accepts**, under the pool's
assumption.  If every process `t` of `procs` starts as the harness starts the emitted pool program and returns,
and the processes' traces satisfy `ParallelAll`, then the input (read by any of them, here `t0`) parses,
con-leche's built-in prelude parses, the pin file parses and decodes, and con-leche's pure fold accepts the
input prepared with the prelude — `main_pipeline_prelude`'s conclusion. -/
theorem main_pipeline_pool (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (procs : List (PState σ)) (t0 : PState σ) (ht0 : t0 ∈ procs)
    (hstart : ∀ t ∈ procs, InitMem t ∧ InitGlobals t codeT ∧ t.be = false)
    (hret : ∀ t ∈ procs, ∃ w, (evaluateHOLFiniteState t mainBodyPool).1 = some (.returned (.val (.word w))))
    (hpool : ParallelAll procs) :
    ∃ nb bs : List (BitVec 8), ⟨.extCall fRead, [], bs.zip nb⟩ ∈ poolTrace t0 ∧
      ∃ r, ConLeche.Frontend.parseChunks [inputOf nb (leNat (nb.take 8))] = .ok r ∧
        ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
          ∃ nbP : List (BitVec 8), ∃ pins, (∃ rP, ConLeche.Frontend.parseBytes
              (inputOf nbP (leNat (nbP.take 8))) = .ok rP ∧ ConPanqueque.Prelude.decodePins rP.decls.toList = some pins) ∧
            ∃ E, ConLeche.PureRun pins (ConLeche.Frontend.preparePrelude pre r.decls).toList ConLeche.Env.empty E := by
  have hpc : ∀ t ∈ procs, ProcConcl (poolTrace t) := fun t ht => by
    obtain ⟨hm, hg, hbe⟩ := hstart t ht
    obtain ⟨w, hw⟩ := hret t ht
    exact main_pool ra hbits t hm hg hbe w hw
  obtain ⟨nb0, bs0, hl0, hbl0, hev0, nbP0, bsP0, hlP0, hblP0, hevP0, rc, hrc, pre, hpre, rP, pins, hrP, hps, hsp0,
    as0, ha0, hd0, hpk0⟩ := hpc t0 ht0
  -- every process worked on the same prepared stream, at the same pin sets
  have hsame : ∀ t ∈ procs, ∃ as : List Nat, (∀ k (hk : k < as.length), ClaimAt (poolTrace t) k as[k]) ∧
      (∀ k, k < (ConLeche.Frontend.preparePrelude pre rc.decls).toList.length → k < as.length ∨
        ∃ j < k, ∃ hj : j < as.length, as[j] ≠ 0 ∧ as[j] ≠ 1) ∧
      ConPanqueque.Bridge.ProcOK pins (ConLeche.Frontend.preparePrelude pre rc.decls).toList as := by
    intro t ht
    obtain ⟨nb, bs, hl, hbl, hev, nbP, bsP, hlP, hblP, hevP, rc', hrc', pre', hpre', rP', pins', hrP', hps', -,
      as, ha, hd, hpk⟩ := hpc t ht
    have e1 : nb = nb0 := by
      have := hpool.1 t ht t0 ht0 _ hev _ hev0 rfl rfl
      rwa [ffiAnswer_zip hbl, ffiAnswer_zip hbl0] at this
    have e2 : nbP = nbP0 := by
      have := hpool.2.1 t ht t0 ht0 _ hevP _ hevP0 rfl rfl
      rwa [ffiAnswer_zip hblP, ffiAnswer_zip hblP0] at this
    subst e1 e2
    rw [hrc] at hrc'
    obtain rfl : rc' = rc := (Except.ok.inj hrc').symm
    rw [hpre] at hpre'
    obtain rfl : pre' = pre := (Except.ok.inj hpre').symm
    rw [hrP] at hrP'
    obtain rfl : rP' = rP := (Except.ok.inj hrP').symm
    rw [hps] at hps'
    obtain rfl : pins' = pins := (Option.some.inj hps').symm
    exact ⟨as, ha, hd, hpk⟩
  -- one answer list per process
  let asOf : PState σ → List Nat := fun t =>
    @dite _ (t ∈ procs) (Classical.propDecidable _) (fun h => Classical.choose (hsame t h)) (fun _ => [])
  have hasOf : ∀ t (ht : t ∈ procs), asOf t = Classical.choose (hsame t ht) := fun t ht => by
    simp only [asOf, dite_eq_left_iff]
    exact (dite_cond_eq_true (eq_true ht)).trans rfl
  let dsP := (ConLeche.Frontend.preparePrelude pre rc.decls).toList
  have hP := ConPanqueque.Bridge.pool_prefix (pinsP := pins) (dsP := dsP) (procs.map asOf)
    (fun k hk => by
      obtain ⟨t', ht', h1, h2⟩ := hpool.2.2 t0 ht0 _ hsp0 k hk
      obtain ⟨ha, hd, -⟩ := Classical.choose_spec (hsame t' ht')
      refine ⟨asOf t', List.mem_map_of_mem ht', ?_⟩
      rw [hasOf t' ht']
      generalize Classical.choose (hsame t' ht') = as at ha hd
      rcases hd k hk with hkl | ⟨j, hj, hjl, hj0, hj1⟩
      · refine ⟨?_, fun j hj => ?_⟩
        · rw [List.getElem?_eq_getElem hkl, h1 _ (ha k hkl)]
        · rcases h2 j hj _ (ha j (by omega)) with e | e
          · left; rw [List.getElem?_eq_getElem (by omega), e]
          · right; rw [List.getElem?_eq_getElem (by omega), e]
      · rcases h2 j hj _ (ha j hjl) with e | e
        · exact absurd e hj0
        · exact absurd e hj1)
    (fun as has => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp has
      rw [hasOf t ht]
      exact (Classical.choose_spec (hsame t ht)).2.2)
  obtain ⟨⟨F, hF⟩, -⟩ := hP
  rw [List.take_of_length_le (Nat.le_refl _)] at hF
  have hsz : (inputOf nb0 (leNat (nb0.take 8))).size < USize.size := by
    have h1 : (inputOf nb0 (leNat (nb0.take 8))).size ≤ nb0.length := by
      simp [inputOf, ByteArray.size]
    rw [USize.size_eq_two_pow, hbits]; rw [hl0] at h1; simp [Lw, LwP] at h1; omega
  refine ⟨nb0, bs0, hev0, rc, ?_, pre, hpre, nbP0, pins, ⟨rP, hrP, hps⟩, _,
    ConLeche.PureRun.of_foldlM (pins := pins) (F := F) dsP (hF F (Nat.le_refl _))⟩
  rw [ConLeche.Frontend.parseChunks_eq_parseBytes [_] (by simpa [ConLeche.Frontend.concatBytes] using hsz)]
  simpa [ConLeche.Frontend.concatBytes] using hrc

end ConPanqueque.Start
