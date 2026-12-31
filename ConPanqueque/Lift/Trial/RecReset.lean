import ConPanqueque.Lift.Trial.RecStart

/-!
# Trial: the start of a record in a new region

**`rec_reset`**: the engine's invariant at `regState fs N` once `region_reset` has run and the counters are written.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK relName ld32_congr pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Nf (LeqRep)
open scoped ConPanqueque.Lift.Nf
open NM.L2 (State NEnt recStart setT)

variable {σ : Type}

theorem regOwn_lo {q : W} (h : Region.RegOwn q) (h1 : 68719477760 ≤ q.toNat) (h2 : q.toNat < 68719477944) : Region.isCtr q ∨ q.toNat = 68719477936 := by
  obtain ⟨o1, o2, o3⟩ := Region.own4_lt (a := q)
  have e8 : Region.MP.toNat = 68719479296 := rfl
  rcases h with (h | h | h | h | h | h | h | h) | h
  · exact .inl h
  · subst h; exact .inr (by decide)
  · unfold Region.isRow at h; omega
  · unfold Region.isCache at h; omega
  · have := o1 h; omega
  · have := o2 h; omega
  · have := o3 h; omega
  · have := Region.allTabs_own h; omega
  · subst h; omega

/-- A region that has been reset, when none of its words has changed. -/
theorem _root_.ConPanqueque.Lift.Region.Post.quiet {C : Ctx} (hC : Region.Dom C) {m0 m m' : W → W} (h : Region.Post C m0 m) (e : ∀ q, Region.RegOwn q → m' q = m q) : Region.Post C m0 m' where
  vt := h.vt.frame fun a ha => e a (.inl (.inr (.inr (.inr (.inr (.inl ha))))))
  ft := h.ft.frame fun a ha => e a (.inl (.inr (.inr (.inr (.inr (.inr (.inl ha)))))))
  ev := h.ev.frame fun a ha => e a (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ha))))))))
  tabs := h.tabs.frame (Region.allTabs_group hC) fun a ha => e a (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ha))))))))
  ctr := h.ctr.frame fun a ha => e a (.inl (ha.elim .inl fun q => .inr (.inl q)))
  cach := h.cach.frame fun a ha => e a (.inl (.inr (.inr (.inr (.inl ha)))))
  old := h.old.trans fun t ht f hf => by
    have ht' : t ∈ Region.allTabs := by rcases (by simpa using ht : t = Region.tLINST ∨ t = Region.tLSINST) with rfl | rfl <;> decide
    exact .inl (hf.frame ((Region.allTabs_group hC).lay t ht') fun a ha => e a (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t, ht', ha⟩)))))))))
  mp := (e _ (.inr rfl)).trans h.mp

theorem peelN_nodes {s t : State} (h : t.nodes = s.nodes) : ∀ k n, NM.L2.peelN t k n = NM.L2.peelN s k n
  | 0, _ => rfl
  | k + 1, n => by rw [NM.L2.peelN, NM.L2.peelN, nodeRow_nodes h]; split <;> first | exact peelN_nodes h k _ | rfl

/-- The ids of a new region: the nodes keep theirs. -/
def idN (I : IdMap) : IdMap := { V := fun _ => 0, F := fun _ => 0, N := I.N, T := fun _ _ => 0 }

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : NM.L2.LvlCmp} {ch : W} {e : List Ent}

/-- **The start of a record in a new region.** -/
theorem rec_reset (hA : DomAll C) (hz : ∀ (a b : NM.L2.Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) {l : List (Nat × Nat)} {c c0 : Lsp}
    (h : EPre (lvlSvc hctx hD hX slot S) (((tb C hD S Lp Rl nn slot cmp ch e).withSip l).withLsp c) nn ty b s I fs) (hl : LitLt fs.nodes S.keep)
    {m0 m2 : W → W} (h0 : ∀ q, ¬ Few q → m0 q = s.mem q) (hP : Region.Post C m0 m2) {N : Nat} (hN : S.keep ≤ N) (hR : RepsN C S m2 (cutN fs.atoms N))
    (hout : ∀ q, ¬ Region.RegOwn q → ¬ BigOwn q → m2 q = m0 q) {b' : W} (hb : TopOK b') (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, ¬ Few q → q ≠ GCHP → s'.mem q = m2 q)
    (e1 : s'.mem GSS = b') (e3 : s'.mem SIPN = 0) (e4 : s'.mem LSPN = 0) (e5 : s'.mem GCHP = 0) (c0n : c0.n = 0) (e6 : s.mem MDc = 0) :
    EPre (lvlSvc hctx hD hX slot S) (((tb C hD S Lp Rl nn slot cmp 0 []).withSip []).withLsp c0) nn gh0 b' s' (idN I) (regState fs N) := by
  have hJ := h.tab.1.1
  have hf := h.far
  have hG : Region.Dom C := hD.reg
  obtain ⟨cells, hp, -⟩ := hf
  have hv := hp.evm
  obtain ⟨V, F, hM⟩ := hv.mach
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hma⟩, hpf⟩, hpr⟩, hfy⟩, hch⟩, hsub⟩, leq⟩, ct⟩, cfg⟩, more⟩, hcls⟩ := hJ
  have n1 : GCHP.toNat = 68719477808 := rfl
  have n2 := GEP_nat
  have nz : fs.nodes.size = nn := hv.nod.sz
  -- what has not changed since the old region
  have tot : ∀ q, ¬ Few q → q.toNat ≠ 68719477808 → ¬ Region.RegOwn q → ¬ BigOwn q → s'.mem q = s.mem q := fun q a1 a2 a3 a4 =>
    (hm q a1 fun x => a2 (by rw [x, n1])).trans ((hout q a3 a4).trans (h0 q a1))
  have cta : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => by
    have := hq.nu
    refine tot q (fun x => by unfold Few at x; omega) (by omega) (fun x => ?_) fun x => ?_
    · have := regOwn_num x; omega
    · have := bigOwn_range x; omega
  -- the new region
  have hP' : Region.Post C m0 s'.mem := hP.quiet hG fun q hq => by
    by_cases a1 : Few q
    · have a2 : q.toNat = 68719477848 ∨ q.toNat = 68719477928 := by
        unfold Few at a1
        have b1 := regOwn_num hq
        have := regOwn_lo hq (by omega) (by omega)
        unfold Region.isCtr at this; omega
      rcases a2 with a2 | a2
      · obtain rfl : q = LSPN := BitVec.eq_of_toNat_eq a2
        exact e4.trans hP.ctr.lspn.symm
      · obtain rfl : q = SIPN := BitVec.eq_of_toNat_eq a2
        exact e3.trans hP.ctr.sipn.symm
    · refine hm q a1 fun x => ?_
      subst x
      have := regOwn_lo hq (by omega) (by omega)
      unfold Region.isCtr at this; omega
  have hF := regState_fresh fs N
  have hx : UpS fs fs := UpS.refl fs
  have hcls' := hcls.keep (g' := ty) hx (fun _ => rfl) cta
  have hS : Stat C S Lp Rl nn slot cmp s'.mem s'.ffi (idN I) (regState fs N) := {
    leq := (LeqRep.mix (b := cutN fs.atoms N) leq).frame hD (.refl (cutN fs.atoms N)) fun q hq => by
      have := LeqOwn.nu hq
      refine tot q (fun x => by unfold Few at x; omega) (by omega) (fun x => ?_) fun x => ?_
      · by_cases w : 68719477760 ≤ q.toNat ∧ q.toNat < 68719477944
        · have := regOwn_lo x w.1 w.2; unfold Region.isCtr at this; omega
        · have := regOwn_num x; omega
      · have := bigOwn_range x; omega
    ct := (CtTab.mix (b := cutN fs.atoms N) (I' := idN I) ct rfl).keep rfl (.refl _) cta
    cfg := (CfgRep.mix (b := cutN fs.atoms N) cfg).keep hφ (.refl (cutN fs.atoms N)) fun q hq => by
      have := AreaGnu hq
      refine tot q (fun x => by unfold Few at x; omega) (by omega) (fun x => ?_) fun x => ?_
      · have := regOwn_num x; omega
      · have := bigOwn_range x; omega
    more := more
    cls := fun c hc hk => by
      obtain ⟨w, y, q1, q2, q3, q4, q5⟩ := hcls'.c c hc hk
      exact ⟨w, y, q1, q2, q3, q4, q5.imp_right fun ⟨r, r1, r2⟩ => ⟨r, r1, r2.reset (lvlOps_mix slot hz) rfl rfl rfl rfl⟩⟩
    ci := hcls'.ci
    ar := fun c hc hk n hn => by obtain ⟨t, ht⟩ := hcls.ar c hc hk n hn; exact ⟨t, (peelN_nodes (s := fs) (t := regState fs N) rfl _ _).trans ht⟩
    nhi := hfy.nhi }
  have hw := hp.wf
  have ma : MInv C noMS s'.mem (idN I) (regState fs N) := hma.now.reset ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun n _ => absN_cut fs.atoms N fs.nodes n, fun _ _ q => q, fun _ _ => rfl⟩ hw
    (fun _ _ => rfl) (fun q hq q1 _ => by
      have hn := hq.num
      refine tot q (fun x => by unfold Few at x; omega) (by omega) (fun x => ?_) fun x => ?_
      · have := regOwn_num x
        have : q.toNat ≠ 68719479296 := fun x => q1 (BitVec.eq_of_toNat_eq x)
        omega
      · have := bigOwn_range x; omega) hP'.mp
    ((tot MDc (by unfold Few; decide) (by decide) (fun x => by have := regOwn_num x; have e : MDc.toNat = 68719479312 := rfl; omega)
      fun x => by have := bigOwn_range x; have e : MDc.toNat = 68719479312 := rfl; omega).trans e6)
  have hJ' := tb_start (hD := hD) hA hP' hF hS (by rw [ld64, ite_eq_left (hG.glob GCHP (by decide) (by decide) (by decide)), e5]) c0 c0n (.of ma (hF.wf ⟨hw.atoms.nin, hw.atoms.inst0, hw.atoms.nls, hw.atoms.lvls0⟩ (nodesOK_cut hw.nodes fun n e x q r => Nat.lt_of_lt_of_le (hl n e x q r) hN)))
  have hK : KvOld m0 := by
    have hK := hv.kv.old fun v hv' => by
      by_cases v0 : v = 0
      · rw [v0, hM.v0]; decide
      · exact hM.V_lt (Nat.pos_of_ne_zero v0) hv'
    have k1 : m0 GEP = s.mem GEP := h0 _ (by unfold Few; omega)
    refine ⟨by rw [k1]; exact hK.1, fun c hc => ?_⟩
    have k2 := KVE_toNat hc
    rw [k1, h0 _ (by unfold Few; omega)]; exact hK.2 c hc
  refine epre_start hP' hG hM.st.val.dom hM.st.fra.dom ?_ rfl (fun _ _ => rfl) hF ⟨hw.atoms.nin, hw.atoms.inst0, hw.atoms.nls, hw.atoms.lvls0⟩
    (nodesOK_cut hw.nodes fun n e x q r => Nat.lt_of_lt_of_le (hl n e x q r) hN) ?_ (fun n hn => hM.idr.N_lt n hn) (fun n n' a1 a2 a3 => hM.idr.N_inj n n' a1 a2 a3)
    ?_ hK (fun c hc => ?_) ⟨hp.evc.hX, hp.evc.dom, hp.evc.slot⟩ hb e1 (hv.hint.same hφ) hJ'
  · obtain ⟨g, ⟨M, nb, cap, r1, -, -, r4, -⟩, -, -⟩ := hM.memo
    refine (tot _ (by unfold Few; decide) (by decide) (fun x => ?_) fun x => ?_).trans ((ld64_some r1.rows).trans r4.win.2.1)
    · have := regOwn_num x; have e : Memo.TYT.toNat = 68719481408 := rfl; omega
    · have := bigOwn_range x; have e : Memo.TYT.toNat = 68719481408 := rfl; omega
  · refine hv.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun q hq => ?_
    unfold AreaN at hq
    refine tot q (fun x => by unfold Few at x; omega) (by omega) (fun x => ?_) fun x => ?_
    · have := regOwn_num x; omega
    · have := bigOwn_range x; omega
  · refine (lvlSvc hctx hD hX slot S).frame m2 s'.mem _ (fun q hq => ?_) hR
    have := (show LvA q ∨ LtA q from hq).imp LvA.num LtA.num
    exact hm q (fun x => by unfold Few at x; omega) fun x => by subst x; omega
  · have k2 := KVE_toNat hc
    refine (hm _ (by unfold Few; omega) fun x => by have := congrArg BitVec.toNat x; omega).trans (hout _ (fun x => ?_) fun x => ?_)
    · have := regOwn_num x; omega
    · have := bigOwn_range x; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.rec_reset
