import ConPanqueque.Front.FoldCall
import ConPanqueque.T.Decl.Jobs
import ConPanqueque.T.Decl.Start

/-! # Calling the pool

After the front end, the pool program announces the record count to the C side (FFI `spawn`, which forks
the worker processes; every process returns from it) and runs the walk from position 0 (`checkJobsGo`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.T.Decl

variable {σ : Type}

def fSpawn := ofString "spawn"

theorem fSpawn_ne : fSpawn ≠ MlString.implode [] := by decide

/-- After the parse: the record count; the count announced to the C side (`spawn`, one fresh cell holding the
count, the word written back checked against it, the cell freed); then the walk from position 0. -/
def poolCallP (Cp : Ctx) (ePS : ExpHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kN0 (.load .one (vv kRB)))
  (.seq (.assign .local kR0 (.var .global gHt))
  (allocP Cp kZ (.const (BitVec.ofNat 64 (8 * 1)))
  (.seq (.store (vv kZ) (vv kN0))
  (.seq (.extCall fSpawn (.const 0) (.const 0) (vv kZ) (.const (BitVec.ofNat 64 (8 * 1))))
  (.seq (.assign .local kBN (.load .one (vv kZ)))
  (.seq (.assign .global gHt (vv kR0))
  (.ite (.cmp .notEqual (vv kBN) (vv kN0)) hang
    (.seq (.call (some (some (.local, kR1), none)) fJobs [vv kRB, .const 0, vv kN0, ePS])
      (.return (vv kR1))))))))))

/-- **A spawn event** in a trace: the record count `n` (the word the C side wrote back, at byte order `b`). -/
def SpawnEv (tr : List HolIoEvent) (b : Bool) (n : Nat) : Prop :=
  ∃ nb bs : List (BitVec 8), nb.length = 8 ∧ bs.length = 8 ∧
    (⟨.extCall fSpawn, [], bs.zip nb⟩ : HolIoEvent) ∈ tr ∧
    ∃ (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat), A0.toNat % 8 = 0 ∧ A0.toNat + 8 < 2 ^ 64 ∧
      j0 + 1 ≤ H.length ∧ ((writeHB H A0 j0 0 nb b)[j0]?.getD 0).toNat = n

theorem spawnEv_keeps (n : Nat) : Keeps (σ := σ) (fun t => SpawnEv t.ffi.ioEvents t.be n) := by
  intro t c ⟨nb, bs, h1, h2, he, rest⟩
  have hb := eval_be' c t
  refine ⟨nb, bs, h1, h2, (evaluateHOLFiniteState_ioEvents_mono c t _ _ rfl).subset he, ?_⟩
  rw [hb]; exact rest

/-- What the pool's run leaves: the spawn event with the record count, and the walk's answer at every
denotation of the pins and the records. -/
def PoolQ (pins : List INatOpPinSet) (L : List IDeclaration) (s : AState) :
    Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ w _ st => SpawnEv st.ffi.ioEvents st.be L.length ∧
    ∀ pinsP dsP, ConRon.Bridge.PinsDenote s.store pins pinsP → ConRon.Bridge.denoteDecls s.store L = some dsP →
      JobsPost pinsP dsP L.length 0 () w s st

/-- A pure-twin answer at every instance of a family, from one instance's existence. -/
theorem specR_forallP {ι : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState}
    {X : ι → Prop} {R : ι → Unit → BitVec 64 → AState → PState σ → Prop} (x0 : ι) (hx0 : X x0)
    (h : ∀ x, X x → SpecR P c s (pure ()) (R x)) :
    SpecR P c s (pure ()) (fun a w s' st => ∀ x, X x → R x a w s' st) := by
  intro t ht
  rcases h x0 hx0 t ht with hs | ⟨w, hn, a, s', hm, -⟩
  · exact Or.inl hs
  refine Or.inr ⟨w, hn, a, s', hm, fun x hx => ?_⟩
  rcases h x hx t ht with hs | ⟨w', hn', a', s'', hm', hr⟩
  · exact absurd hn (stop_ne_returned hs _)
  · rw [hn] at hn'
    simp only [Option.some.injEq, PanSemResultExact.returned.injEq, ValueHOL.val.injEq,
      HolWordLab.word.injEq] at hn'
    rw [hm] at hm'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm'
    obtain ⟨-, e2⟩ := hm'
    cases a; cases a'
    rw [hn', e2]
    exact hr

theorem denoteDecls_of_all {st : EStore} : ∀ (ds : List IDeclaration),
    (∀ d ∈ ds, ∃ x, denoteDecl st d = some x) → ∃ xs, ConRon.Bridge.denoteDecls st ds = some xs
  | [], _ => ⟨[], rfl⟩
  | d :: ds, h => by
    obtain ⟨x, hx⟩ := h d (by simp)
    obtain ⟨xs, hxs⟩ := denoteDecls_of_all ds (fun d' hd' => h d' (by simp [hd']))
    exact ⟨x :: xs, by simp [ConRon.Bridge.denoteDecls, hx, hxs]⟩

theorem allocP_congr' {C C' : Ctx} (h1 : C.HB = C'.HB) (h2 : C.HN = C'.HN) (x : MlS) (eN : ExpHOL 64)
    (rest : ProgHOL 64) : allocP C x eN rest = allocP C' x eN rest := by
  unfold allocP; rw [h1, h2]

theorem jobsCodes_St {C : Ctx} (hc : JobsCodes C) (St : EStore) : JobsCodes (ctxSt C St) :=
  ⟨⟨foldCodes_St hc.pc.fc St, by ctx_tr hc.pc.ins, by ctx_tr hc.pc.pos⟩, hc.jobs⟩

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

set_option maxHeartbeats 4000000 in
/-- **The pool's call** after the parse: the spawn event with the record count, then the walk from position 0
at every denotation of the pins and the records (`PoolQ`). -/
theorem poolCall_spec (pins : List INatOpPinSet) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx)
    (hok : CtxOK C) (hjc : JobsCodes C) (hfr : FrontOK C) (hsl : ScrLay C) (hHB : C.HB.toNat % 8 = 0)
    (hs : C.side = false) (hpl : C.saved = none)
    (hfe : C.fe = feStart C.pins) (s : AState) (hA : denoteN s.store.ns default = some .anonymous) (Γ : Env)
    (D : List MlS) (hD : ∀ x ∈ [kN0, kR1, kR0, kZ, kBN], x ∈ D)
    (st : StateD) (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (hd : ∀ k (hk : k < st.decls.size), (denoteDecl s.store st.decls[k]).isSome)
    (hlen : st.decls.size < 2 ^ 62) (hRB : Γ.get kRB = some (cellA C rb))
    (hpo : ConRon.Bridge.PinsOK s) (hpp : ConRon.Bridge.PersPins s) (pinsP : List ConLeche.NatOpPinSet)
    (hpins : ConRon.Bridge.PinsDenote s.store pins pinsP) (hbi : BasisInv C)
    (xPS : MlS) (hxPS : xPS ≠ kBN ∧ xPS ≠ kZ ∧ xPS ≠ kR0 ∧ xPS ≠ kN0) (wPS : BitVec 64) (hePS : Γ.get xPS = some wPS)
    (hPS : wPS = 0 ∨ SetsRep C.HB C.H wPS pins) {Cp : Ctx} (hCHB : Cp.HB = C.HB) (hCHN : Cp.HN = C.HN) :
    SpecR (Inv (σ := σ) C s Γ [] D) (poolCallP Cp (vv xPS)) s (pure ())
      (PoolQ pins st.decls.toList s) := by
  refine specR_atEntry fun t0 ht0 => ?_
  have hx0 : Ext C.St s.store := ht0.sr.floor
  have hst : ConRon.Bridge.StateOK s := ⟨ht0.sr.twf⟩
  refine specR_invRaise (R' := PoolQ pins st.decls.toList s) ?_ (fun _ _ _ _ _ h => h)
  let C' := ctxSt C s.store
  obtain ⟨rs, hrs, hb, hrec⟩ := registry_block (C := ctxSt C s.store) (by ctx_tr hfr) hA (hbi.mono hx0)
    (declsRel_St hfs.dr s.store) hd
  have hrec' : ∀ j (hj : j < rs.length), RecOK C' rs[j].1 rs[j].2 := by
    intro j hj; have := hrec j hj; rwa [show ctxH (ctxSt C s.store) C.H = C' from by cases C; rfl] at this
  have hlenR : rs.length = st.decls.size := by
    have := congrArg List.length hrs; simpa using this
  have hdd0 : ∀ d ∈ rs.map Prod.snd, (∃ x, denoteDecl s.store d = some x) ∧ ConPanqueque.Bridge.IsFrontDecl C.pins d := by
    intro d hdm
    rw [hrs] at hdm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hdm
    refine ⟨Option.isSome_iff_exists.mp (by simpa using hd k (by simpa using hk)), declsRel_value hfs.dr _ hdm⟩
  have hL : st.decls.toList.length = rs.length := by rw [hlenR]; simp
  rw [show PoolQ pins st.decls.toList s = PoolQ (σ := σ) pins (rs.map Prod.snd) s by rw [hrs]]
  obtain ⟨h1, -, h3, h4, -⟩ := hfs.dr
  have hrbH : rb < C'.H.length := by show rb < C.H.length; omega
  refine specR_heapLoadI (C := C') kN0 (vv kRB) rb hrbH (hD _ (by simp))
    (by simp only [sev, vv]; rw [hRB]; rfl) ?_
  have hcnt : C'.H[rb] = BitVec.ofNat 64 rs.length := by
    rw [hlenR]; show C.H[rb] = _
    rw [List.getElem?_eq_getElem (by omega)] at h1; exact Option.some.inj h1
  rw [hcnt]
  -- the spawn: a fresh cell holding the count
  refine specR_markI kR0 (hD _ (by simp)) (fun H0 hp0 => ?_)
  refine specR_atEntry fun t1 ht1 => ?_
  obtain ⟨Hx, -, hax⟩ := ht1.sr.heap
  have hlay : C.HB.toNat + 8 * C.HN < 2 ^ 64 := hax.lay
  rw [allocP_congr' (C' := ctxH C' H0) hCHB hCHN]
  refine specR_allocI kZ _ 1 (by decide) (hD _ (by simp)) (fun v => rfl) (fun H' ws hpH' hws hroom => ?_)
  have hHN : H'.length + 1 ≤ C.HN := hroom
  refine specR_heapStoreI (ctxOK_H (ctxOK_St hok _) _) (vv kZ) (vv kN0) H'.length (by simp [ctxH, hws])
    (BitVec.ofNat 64 rs.length) (by simp [sev, Env.get]; rfl)
    (by simp +decide [sev, Env.get]) ?_
  show SpecR (Inv (ctxH C' ((H' ++ ws).set H'.length (BitVec.ofNat 64 rs.length))) s _ [] D) _ s _ _
  generalize hH1 : (H' ++ ws).set H'.length (BitVec.ofNat 64 rs.length) = H1
  have hH1l : H1.length = H'.length + 1 := by rw [← hH1]; simp [hws]
  have hp01 : H0 <+: H1 := by rw [← hH1]; exact prefix_set_ge (hpH'.trans (List.prefix_append _ _)) _ hpH'.length_le _
  refine specR_ffiwI (ctxH C' H1) (ctxOK_H (ctxOK_St hok _) _) s _ _ _ H'.length 1 fSpawn kZ
    (cellA_al hHB _ (by show C.HB.toNat + 8 * H'.length < 2 ^ 64; omega)) (by show _ ≤ H1.length; omega)
    (by rw [cellA_toNat _ (by show C.HB.toNat + 8 * H'.length < 2 ^ 64; omega)]
        show C.HB.toNat + 8 * H'.length + 8 * 1 < 2 ^ 64; omega)
    (by simp [Env.get]; rfl) fSpawn_ne (by decide) (fun nb bs b hnb hbs => ?_)
  generalize hHw : writeHB H1 (cellA C H'.length) H'.length 0 nb b = Hw
  have hHw' : writeHB (ctxH C' H1).H (cellA (ctxH C' H1) H'.length) H'.length 0 nb b = Hw := hHw
  rw [hHw']
  have hHwl : Hw.length = H'.length + 1 := by rw [← hHw, writeHB_length]; exact hH1l
  have hp0w : H0 <+: Hw := by
    rw [← hHw]; exact writeHB_prefix _ _ _ _ H0 hp01 hpH'.length_le 0 nb
  have hΦ := keeps_ev_be (σ := σ) (⟨.extCall fSpawn, [], bs.zip nb⟩ : HolIoEvent) b
  refine specR_mono (specR_keep hΦ (R := fun _ w _ st => st.be = b →
      (⟨.extCall fSpawn, [], bs.zip nb⟩ : HolIoEvent) ∈ st.ffi.ioEvents →
      PoolQ pins (rs.map Prod.snd) s () w s st) ?_)
    (fun t ht => ht) (fun a w s' st ⟨h1, he, hb'⟩ => h1 hb' he)
  have hj : H'.length < Hw.length := by omega
  refine UD.specR_heapLoadI' (C := ctxH C' Hw) kBN (vv kZ) H'.length (Hw[H'.length]'hj)
    (List.getElem?_eq_getElem hj) (hD _ (by simp)) (by simp [sev, Env.get]; rfl) ?_
  refine specR_resetI kR0 H0 hp0w (by simp +decide [Env.get]; rfl) ?_
  generalize hwn : Hw[H'.length]'hj = wn
  refine specR_ifI _ (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual wn (BitVec.ofNat 64 rs.length) then 1 else 0)
    (by simp +decide [sev, Env.get]) (fun _ => specR_hangI) (fun hne => ?_)
  have hwi : wn = BitVec.ofNat 64 rs.length := by
    refine Classical.byContradiction fun hc' => ?_
    have h1 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual wn (BitVec.ofNat 64 rs.length) = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc']
    rw [h1] at hne; exact absurd hne (by decide)
  have hsp : ∀ (st : PState σ), st.be = b → (⟨.extCall fSpawn, [], bs.zip nb⟩ : HolIoEvent) ∈ st.ffi.ioEvents →
      SpawnEv st.ffi.ioEvents st.be (rs.map Prod.snd).length := by
    intro st hbe he
    rw [hbe]
    refine ⟨nb, bs, by rw [hnb], by rw [hbs], he, H1, cellA C H'.length, H'.length,
      cellA_al hHB _ (by omega), by rw [cellA_toNat _ (by omega)]; omega, by omega, ?_⟩
    rw [hHw, List.getElem?_eq_getElem hj, Option.getD_some, hwn, hwi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), List.length_map]
  -- the walk, at every denotation
  let C0 := ctxH C' H0
  have hden0 : ∃ dsP, ConRon.Bridge.denoteDecls s.store (rs.map Prod.snd) = some dsP := by
    exact denoteDecls_of_all (rs.map Prod.snd) (fun d hd => (hdd0 d hd).1)
  obtain ⟨dsP0, hdsP0⟩ := hden0
  refine specR_mono (specR_forallP (X := fun (x : List ConLeche.NatOpPinSet × List ConLeche.Declaration) =>
      ConRon.Bridge.PinsDenote s.store pins x.1 ∧ ConRon.Bridge.denoteDecls s.store (rs.map Prod.snd) = some x.2)
      (R := fun x => JobsPost x.1 x.2 rs.length 0) (pinsP, dsP0) ⟨hpins, hdsP0⟩ (fun x ⟨hx1, hx2⟩ => ?_))
    (fun t ht => ht) (fun _ w _ st hJ hb' he => ⟨hsp st hb' he, fun pinsP' dsP' h1 h2 => by
      have := hJ (pinsP', dsP') ⟨h1, h2⟩; rw [List.length_map]; exact this⟩)
  have hp0' : C.H <+: H0 := hp0
  refine specR_callRetP (C := C0) kR1 fJobs joParams [vv kRB, .const 0, vv kN0, vv xPS] joBody
    [cellA C rb, BitVec.ofNat 64 0, BitVec.ofNat 64 rs.length, wPS] (by decide) rfl (hD _ (by simp))
    (jobsCodes_H (jobsCodes_St hjc s.store) H0).jobs
    ⟨(by simp +decide [sev, vv, Env.get_cons]; exact hRB), rfl,
      (by simp +decide [sev, vv, Env.get_cons]),
      (by simp only [sev, vv, Env.get_cons, if_neg hxPS.1, if_neg hxPS.2.1, if_neg hxPS.2.2.1, if_neg hxPS.2.2.2]
          exact hePS), trivial⟩
    (JobsPost x.1 x.2 rs.length 0) (jobsPost_mono _ _ _ _) (fun u hu _ hlk => ?_)
  refine Knot.specR_of_pre u (pre_of_lookups hu joParams _ rfl hlk) ?_
  have hseq : ConPanqueque.Bridge.SeqOK ConLeche.Env.empty C0.fe s := by
    have h := ConPanqueque.Bridge.seqOK_start hst hpo hpp
    rw [hu.pins, driverFE_feStart] at h
    show ConPanqueque.Bridge.SeqOK ConLeche.Env.empty C.fe s
    rw [hfe]; exact h
  exact jobs_spec pins ra rs rb (by omega) wPS x.1 x.2 rs.length 0 C0 s (ctxOK_H (ctxOK_St hok _) _)
    (jobsCodes_H (jobsCodes_St hjc s.store) H0) (by ctx_tr hfr) ⟨hsl.sep, hsl.fld, hsl.flm⟩ hHB (Or.inr rfl)
    (hPS.imp id (setsRep_mono hp0' pins wPS)) hA hs hpl (hfe ▸ tblGate_start _) (hfe ▸ flagsOK_start _)
    (by show LitsPinned C.fe C.pins; rw [hfe]; exact litsPinned_start _) (blkAt_mono hb hp0') (fun j hj _ => recOK_new (hrec' j hj) hp0')
    (by simp) (by simp)
    ⟨by rw [List.take_zero]; exact hseq, fun pd hpd => ConPanqueque.Bridge.isChecked_of_front hpo (by
        rw [hu.pins]; exact (hdd0 pd hpd).2), hx1, hx2⟩

end


end ConPanqueque.Front
