import ConPanqueque.Lift.Trial.StrBytes

/-!
# Trial: a literal as a list

**`lit_list_eng`**: `lit_list` is `litList2`; **`byte_lit_data_eng`**: `byte_lit_data` is `byteData`; `str_lit_of_list_eng`: `str_lit_of_list` is `strBuild`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat slot4 slot4_shift slot4_toNat addK ld32_congr lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (AtomOps VOK mkApp2)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}
  {b1 : W} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh}

/-- **`mk_app`** with its arguments on the scratch stack. -/
theorem mk_app_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f : Nat} {more : List Nat} {p : W} (hf : VOK fs f) (hm : ∀ x ∈ more, VOK fs x)
    (hx : ArgsAt C s.mem p (more.map I.V)) (hp : SSBn ≤ p.toNat) :
    wp (Nm.l_mk_app C (I.V f) p (BitVec.ofNat 64 more.length)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => mkApp2 f more fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  have hs1 : SSBn = 143881404416 := rfl
  obtain ⟨⟨cells, hq, hT⟩, hCo, hJ⟩ := h
  refine (hq.evm.mkApp hq.evc hq.top hf.1 hf.2 hm hx (by omega)).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hq.evc hq.top hq.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨q, -⟩
    obtain ⟨g, -, -⟩ := NM.L2.appG hq.wf hq.cok hf hm q
    exact ⟨g.le, g.wf, g.cok, by rw [NM.L2.mkApp2_c q]⟩
  · rintro v fs' I' ⟨q, q2⟩
    exact ⟨q, (NM.L2.appG hq.wf hq.cok hf hm q).2.1, q2⟩

/-- **A word is written** to the scratch stack, above the caller's part. -/
theorem EMid.wr (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) {p w : W} (h4 : p.toNat % 4 = 0) (h1 : b.toNat ≤ p.toNat) (h0 : SSBn ≤ b.toNat) (h2 : p.toNat + 4 ≤ 148176371712)
    (hw : w.toNat < 2 ^ 32) : ∃ m1, st32 C s1.mem p w = some m1 ∧ EMid L T nn ty b b1 m φ I fs ty1 { s1 with mem := m1 } I1 fs1 ∧ ld32 C m1 p = some w ∧
      ∀ q : W, q.toNat % 4 = 0 → q ≠ p → ld32 C m1 q = ld32 C s1.mem q := by
  have hs1 : SSBn = 143881404416 := rfl
  have e1 := GSS_nat
  have q8 := align8_toNat p
  have hin : AreaT (align8 p) := by unfold AreaT; omega
  have hss : s1.mem GSS = b1 := by obtain ⟨cells, hp, -⟩ := h.pre.far; exact hp.evm.ss
  obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := s1.mem) w h4 (h.pre.evc.dom _ (by omega) (by simp [hin]))
  refine ⟨m1, r0, h.scr hV (fun a a1 _ => r3 a fun e => a1 (e ▸ hin)) ((r3 GSS (ne_of_toNat (by omega))).trans hss) h.pre.top h.up
    (fun a a1 a2 a3 => r2 a a2 fun e => by rw [e] at a3; omega), by rw [r1, lo32_small hw], r2⟩
end
end ConPanqueque.Lift.Stores

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat slot4 slot4_shift slot4_toNat addK ld32_congr lo32_small)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K rowD internV mkApp2 mkNatM litList2 litGo atomM byteData ebind_ok)

variable {σ : Type}

/-- The elements of a string or of a byte array. -/
def LitL (a : Atoms) (k x : Nat) (l : List Nat) : Prop := (k = 4 ∧ ∃ s, a.lit k x = .strVal s ∧ l = s.toList.map Char.toNat) ∨
  (k = 5 ∧ ∃ d, a.lit k x = .byteArrayVal d ∧ l = d.data.toList.map UInt8.toNat)

theorem LitL.uniq {a : Atoms} {k x : Nat} {l l' : List Nat} (h : LitL a k x l) (h' : LitL a k x l') : l = l' := by
  rcases h with ⟨rfl, s, h1, rfl⟩ | ⟨rfl, s, h1, rfl⟩ <;> rcases h' with ⟨e, s', h1', rfl⟩ | ⟨e, s', h1', rfl⟩
  · rw [h1] at h1'; rw [Literal.strVal.inj h1']
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · rw [h1] at h1'; rw [Literal.byteArrayVal.inj h1']

theorem LitL.mono {a a' : Atoms} {k x : Nat} {l : List Nat} (h : LitL a k x l) (hr : a.litR k x) (hx : a.Ext a') : LitL a' k x l := by
  unfold LitL at h ⊢; rw [(hx.lit k x hr).2]; exact h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The words of a blob. -/
theorem _root_.ConPanqueque.Lift.Stores.EPre.blob (hB : DomBl C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {k x : Nat} {l : List Nat} (hl : fs.atoms.litR k x) (hL : LitL fs.atoms k x l) :
    ∃ p, ld64 C s.mem (126701535232 + nw x <<< (3 : Nat)) = some p ∧ ld32 C s.mem p = some (nw l.length) ∧ l.length < 2 ^ 32 ∧
      ∀ (n : Nat) v, l[n]? = some v → ld32 C s.mem (p + 8 + nw n <<< (2 : Nat)) = some (nw v) ∧ v < 2 ^ 32 := by
  obtain ⟨N, off, L, nb, P, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  obtain ⟨⟨x0, x1⟩, hLB⟩ : (1 ≤ x ∧ x < nb) ∧ LitL fs.atoms k x (B x) := by
    rcases hL with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨q1, q2⟩ := (h3.str x).mp hl
      obtain ⟨z, z1, z2⟩ := h3.strV x q1.1 q1.2 q2
      exact ⟨q1, .inl ⟨rfl, z, z1, z2⟩⟩
    · obtain ⟨q1, q2⟩ := (h3.byt x).mp hl
      obtain ⟨z, z1, z2⟩ := h3.bytV x q1.1 q1.2 q2
      exact ⟨q1, .inr ⟨rfl, z, z1, z2⟩⟩
  obtain rfl := hL.uniq hLB
  have n1 := h2.n1; have e2 := h2.e2
  obtain ⟨r1, r2, r3⟩ := h2.rg x x0 x1
  obtain ⟨a1, a2, a3⟩ := h2.adr x0 x1
  have hb := bli_toNat (i := x) (by omega)
  refine ⟨nw (P x), ?_, ?_, by omega, fun n v hv => ?_⟩
  · show ld64 C s.mem (bli x) = _
    rw [ld64, ite_eq_left (hB.pool _ (by omega) (by omega) (by omega)), h2.row x x0 x1]
  · rw [ld32_eq C _ (by omega), align8_lo (by omega), ite_eq_left (hB.pool _ (by omega) (by omega) (by omega)), ite_eq_left (by omega), h2.hd x x0 x1, hdW,
      lo32_or_shl (by rw [nw_toNat (by omega)]; omega)]
  · have := (List.getElem?_eq_some_iff.mp hv).1
    rw [slot4_shift, nw_toNat (by omega)]
    exact h2.el x x0 x1 n v hv

/-- **The level list `[0]`.** -/
theorem zero_list_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {p : W} (hp : ArgsAt C s.mem p [nw 0]) (p1 : SSBn ≤ p.toNat)
    (p2 : p.toNat + 4 ≤ 148176371712) :
    wp (Nm.l_ll_mk C p 1 0) (fun y s' => ∃ l a' ty', atomM litOps.zeroList fs = .ok (l, { fs with atoms := a' }) ∧ y = nw l ∧ l < 2 ^ 32 ∧ l < a'.nls ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I { fs with atoms := a' }) X s := by
  have hr := h.rep
  have hf : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  obtain ⟨r1, P1, hP1, h26, R1, R2⟩ := hr.1.ls
  have hz := hr.1.lv.zero; have h0 := hr.1.lv.pos
  refine (llAt_lvl hctx hD hX slot S s fs.atoms p [0] h.lrep hf hp (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨h0, by decide⟩) (by decide) p1 (by exact p2)).imp ?_ fun _ _ _ x => x
  rintro y s' ⟨f1, j, a', k1, rfl, k2, k3, k4, k5, k6⟩
  obtain ⟨ty', st⟩ := h.atoms' hV f1 k3 k5 k6
  refine ⟨j, a', ty', ?_, rfl, k2, k4, st⟩
  have q : litOps.zeroList fs.atoms = .ok (j, a') := by
    dsimp only [litOps]
    rw [ite_eq_left ⟨h0, hz, R1.inj⟩, ← k1]
    show _ = Except.ok (putLvls fs.atoms [fs.atoms.lvl 0])
    rw [hz]
  unfold atomM; rw [q]

theorem litGo_drop {li : LitOps} {c o a : Nat} {l : List Nat} {j v : Nat} (hv : l[j]? = some v) : litGo li c o (l.drop j) a = fun s => (do
    let (a, s1) ← litGo li c o (l.drop (j + 1)) a s
    let (lit, s2) ← mkNatM li v s1
    let (v, s3) ← mkApp2 o [lit] s2
    mkApp2 c [v, a] s3) := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hv
  rw [List.drop_eq_getElem_cons h1, h2, litGo]

set_option maxHeartbeats 8000000 in
/-- **`lit_list`**. -/
theorem lit_list_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {ec oc k x : Nat} {l : List Nat} (hec : ec < 2 ^ 27) (hoc : oc < 2 ^ 27) (hl : fs.atoms.litR k x) (hL : LitL fs.atoms k x l) :
    wp (Nm.l_lit_list C (nw ec) (nw oc) (nw x)) (fun y s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => litList2 litOps ec oc fs.cfg.listNil fs.cfg.listCons l fs = .ok (v, fs') ∧ VOK fs' v ∧ y = I'.V v) s') X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hb := h.top
  have b1 := hb.lo; have b2 := hb.al
  dsimp only [Nm.l_lit_list, Nm.s_lit_list]
  refine wp_ev (a := b) (by exact h.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun q => ?_)
  have hbS : b.toNat ≤ 148176367616 := by rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at q; omega
  clear q
  have b16 : (b + 16).toNat = b.toNat + 16 := addK b 16 (by omega)
  have b4 : (b + 4).toNat = b.toNat + 4 := addK b 4 (by omega)
  obtain ⟨u1, hm1⟩ := (EMid.refl h).room hV (b2 := b + 16) ⟨by omega, by omega, by omega⟩ (by omega)
  refine wp_upd (m := upd1 s.mem GSS (b + 16)) (by exact u1) ?_
  obtain ⟨m2, w1, hm2, w2, -⟩ := hm1.wr hV (p := b) (w := 0) b2 (Nat.le_refl _) b1 (by omega) (by decide)
  refine wp_upd (m := m2) (by exact w1) (wp_retS (wp_call ((zero_list_eng (s := St.dec ⟨m2, s.clock, s.ffi⟩) hV hm2.pre.dec (p := b)
    ⟨b2, by show _ + 4 * 1 < _; omega, fun j y hj => ?_⟩ b1 (by omega)).imp ?_ fun _ _ _ x => wp_throw x)))
  · cases j with
    | zero => rw [slot4_zero, ← Option.some.inj hj]; exact w2
    | succ j => exact nomatch hj
  rintro _ s1 ⟨l0, a1, ty1, r1, rfl, l32, lnl, st1⟩
  have hm3 := hm2.dec.step st1
  generalize hf1 : ({ fs with atoms := a1 } : NM.L2.State) = fs1 at r1 st1 hm3
  have lnl : l0 < fs1.atoms.nls := by rw [← hf1]; exact lnl
  clear st1 hm2 w1 w2
  refine wp_popS (wp_call ((mk_const_eng (s := s1.dec) (ls := 0) hV hm3.pre.dec hec hm3.pre.wf.atoms.nls (by decide)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s2 ⟨et, fs2, I2, ty2, ⟨r2, v2, -, rfl⟩, st2⟩
  have hm4 := hm3.dec.step st2
  obtain ⟨c1, c2⟩ := (hG hm4.pre.tab).nil
  rw [hm4.le.cfg] at c1 c2
  refine wp_ev (a := nw fs.cfg.listNil) (by exact c1) (wp_popS (wp_call ((mk_const_eng (s := s2.dec) (ls := l0) hV hm4.pre.dec c2 (Nat.lt_of_lt_of_le lnl st2.le.atoms.nls) l32).imp ?_
    fun _ _ _ x => wp_throw x)))
  rintro _ s3 ⟨ni, fs3, I3, ty3, ⟨r3, v3, -, rfl⟩, st3⟩
  have hm5 := hm4.dec.step st3
  have et3 : VOK fs3 et := ⟨v2.1, Nat.lt_of_lt_of_le v2.2 st3.grow.vals⟩
  rw [← st3.ext.V et v2.2]
  refine wp_popS (wp_call ((mk_app1_eng (s := s3.dec) hV hm5.pre.dec v3 et3).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s4 ⟨acc0, fs4, I4, ty4, ⟨r4, v4, rfl⟩, st4⟩
  have hm6 := hm5.dec.step st4
  obtain ⟨c1, c2⟩ := (hG hm6.pre.tab).cons
  rw [hm6.le.cfg] at c1 c2
  have lnl4 : l0 < fs4.atoms.nls := Nat.lt_of_lt_of_le lnl ((st2.trans (st3.at rfl rfl)).trans (st4.at rfl rfl)).le.atoms.nls
  refine wp_ev (a := nw fs.cfg.listCons) (by exact c1) (wp_popS (wp_call ((mk_const_eng (s := s4.dec) (ls := l0) hV hm6.pre.dec c2 lnl4 l32).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro _ s5 ⟨co, fs5, I5, ty5, ⟨r5, v5, -, rfl⟩, st5⟩
  have hm7 := hm6.dec.step st5
  have et5 : VOK fs5 et := ⟨v2.1, Nat.lt_of_lt_of_le et3.2 (st4.grow.trans st5.grow).vals⟩
  have e5 : I3.V et = I5.V et := by rw [st5.ext.V et (Nat.lt_of_lt_of_le et3.2 st4.grow.vals), st4.ext.V et et3.2]
  rw [e5]
  refine wp_popS (wp_call ((mk_app1_eng (s := s5.dec) hV hm7.pre.dec v5 et5).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s6 ⟨cn, fs6, I6, ty6, ⟨r6, v6, rfl⟩, st6⟩
  have hm8 := hm7.dec.step st6
  refine wp_popS (wp_call ((mk_const_eng (s := s6.dec) (ls := 0) hV hm8.pre.dec hoc hm8.pre.wf.atoms.nls (by decide)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s7 ⟨o, fs7, I7, ty7, ⟨r7, v7, -, rfl⟩, st7⟩
  have hm9 := hm8.dec.step st7
  have bl : ∀ {s' : St σ} {ty' : Gh} {b' : W} {I' : IdMap} {fs' : NM.L2.State}, EPre (lvlSvc hctx hD hX slot S) T nn ty' b' s' I' fs' → fs.Le fs' →
      ∃ p, ld64 C s'.mem (126701535232 + nw x <<< (3 : Nat)) = some p ∧ ld32 C s'.mem p = some (nw l.length) ∧ l.length < 2 ^ 32 ∧
        ∀ (n : Nat) v, l[n]? = some v → ld32 C s'.mem (p + 8 + nw n <<< (2 : Nat)) = some (nw v) ∧ v < 2 ^ 32 := fun hp hle =>
    hp.blob hBl (hle.atoms.lit k x hl).1 (hL.mono hl hle.atoms)
  obtain ⟨p, p1, p2, p3, -⟩ := bl hm9.pre hm9.le
  refine wp_popS (wp_call ?_)
  dsimp only [Nm.l_blob_ptr, Nm.s_blob_ptr]
  refine wp_ev (a := p) (by exact p1) (wp_pure (wp_ev (a := nw l.length) (by exact p2) (wp_popS (wp_seqI (fun vs s' => ∃ y v fs' I' ty', vs.getD 9 0 = b ∧ vs.getD 5 0 = y ∧ y = I'.V v ∧ VOK fs' v ∧
    litGo litOps cn o l acc0 fs7 = .ok (v, fs') ∧ EMid (lvlSvc hctx hD hX slot S) T nn ty b (b + 16) s.mem s.ffi I fs ty' s' I' fs') ?_ ?_))))
  · have a7 : VOK fs7 acc0 ∧ I7.V acc0 = I4.V acc0 := by
      have q5 := Nat.lt_of_lt_of_le v4.2 st5.grow.vals
      have q6 := Nat.lt_of_lt_of_le q5 st6.grow.vals
      exact ⟨⟨v4.1, Nat.lt_of_lt_of_le q6 st7.grow.vals⟩, by rw [st7.ext.V _ q6, st6.ext.V _ q5, st5.ext.V _ v4.2]⟩
    have c7 : VOK fs7 cn ∧ I7.V cn = I6.V cn := ⟨⟨v6.1, Nat.lt_of_lt_of_le v6.2 st7.grow.vals⟩, st7.ext.V _ v6.2⟩
    rw [← a7.2, ← c7.2]
    obtain ⟨R, hR⟩ : ∃ R : List W, R = [b, nw ec, nw oc, nw x] := ⟨_, rfl⟩
    refine wp_while (fun vs s' => ∃ j v fs' I' ty' u1 u2 u3 u4 u5, j ≤ l.length ∧ vs = [nw j, u1, I7.V o, I7.V cn, u2, I'.V v, u3, u4, u5, b, nw ec, nw oc, nw x] ∧ VOK fs' v ∧
      litGo litOps cn o (l.drop j) acc0 fs7 = .ok (v, fs') ∧ fs7.Le fs' ∧ VOK fs' o ∧ VOK fs' cn ∧ I'.V o = I7.V o ∧ I'.V cn = I7.V cn ∧
      EMid (lvlSvc hctx hD hX slot S) T nn ty b (b + 16) s.mem s.ffi I fs ty' s' I' fs') ?_
      ⟨l.length, acc0, fs7, I7, ty7, _, _, _, _, _, Nat.le_refl _, rfl, a7.1, by rw [List.drop_length]; rfl, .refl _, v7, c7.1, rfl, rfl, hm9.dec⟩
    clear hm3 hm4 hm5 hm6 hm7 hm8 hm9 st2 st3 st4 st5 st6 st7
    rintro _ t0 ⟨j, v, f0, J0, ty0, u1, u2, u3, u4, u5, hj, rfl, hv, hgo, hle, ho, hc, eo, ec', hm⟩
    refine ⟨nw j, rfl, fun q => ?_, fun q => ?_⟩
    · obtain rfl : j = 0 := nw_inj (by omega) (by decide) q
      exact ⟨_, v, f0, J0, ty0, rfl, rfl, rfl, hv, by rw [List.drop_zero] at hgo; exact hgo, hm⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_ne_zero fun e => q (by rw [e]; rfl)).symm⟩
      have ei : nw (i + 1) - 1 = nw i := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
      obtain ⟨z, hz⟩ : ∃ z, l[i]? = some z := ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨p, p1, -, -, p4⟩ := bl hm.pre hm.le
      obtain ⟨p5, p6⟩ := p4 i z hz
      refine wp_call ?_
      refine wp_ev (a := p) (by exact p1) (wp_pure (wp_ev (a := nw z) (by show ld32 C t0.mem (p + 8 + (nw (i + 1) - 1) <<< (2 : Nat)) = _; rw [ei]; exact p5) (wp_popS (wp_call
        ((mk_small_eng (s := t0.dec.dec.dec) hV hB hS hm.dec.dec.dec.pre (nw z)).imp ?_ fun _ _ _ x => wp_throw x)))))
      rintro _ t1 ⟨li, f1, J1, ty1, ⟨g1, g2, rfl⟩, k1⟩
      rw [nw_toNat p6] at g1
      have n1 := hm.dec.dec.dec.step k1
      have o1 : VOK f1 o := ⟨ho.1, Nat.lt_of_lt_of_le ho.2 k1.grow.vals⟩
      have eo1 : I7.V o = J1.V o := by rw [k1.ext.V o ho.2, eo]
      show wp (PM.popS _ ((Nm.l_mk_app1 C (I7.V o) (J1.V li)).call _ _)) _ _ _
      rw [eo1]
      refine wp_popS (wp_call ((mk_app1_eng (s := t1.dec) hV n1.dec.pre o1 g2).imp ?_ fun _ _ _ x => wp_throw x))
      rintro _ t2 ⟨xv, f2, J2, ty2, ⟨g3, g4, rfl⟩, k2⟩
      have n2 := n1.dec.step k2
      have cv : VOK f2 cn ∧ J2.V cn = I7.V cn := by
        have q1 := Nat.lt_of_lt_of_le hc.2 k1.grow.vals
        exact ⟨⟨hc.1, Nat.lt_of_lt_of_le q1 k2.grow.vals⟩, by rw [k2.ext.V _ q1, k1.ext.V _ hc.2, ec']⟩
      have av : VOK f2 v ∧ J2.V v = J0.V v := by
        have q1 := Nat.lt_of_lt_of_le hv.2 k1.grow.vals
        exact ⟨⟨hv.1, Nat.lt_of_lt_of_le q1 k2.grow.vals⟩, by rw [k2.ext.V _ q1, k1.ext.V _ hv.2]⟩
      obtain ⟨m3, y1, n3, y2, -⟩ := n2.wr hV (p := b) (w := J2.V xv) b2 (Nat.le_refl _) b1 (by omega) (n2.pre.vlt g4)
      obtain ⟨m4, y3, n4, y4, y5⟩ := n3.wr hV (p := b + 4) (w := J2.V v) (by omega) (by omega) b1 (by omega) (n3.pre.vlt av.1)
      refine wp_upd (m := m3) (by exact y1) (wp_upd (m := m4) (by show st32 C m3 (b + 4) (J0.V v) = _; rw [← av.2]; exact y3) (wp_popS ?_))
      have hargs : ArgsAt C m4 b ([xv, v].map J2.V) := ⟨b2, by show _ + 4 * 2 < _; omega, fun j y hj => by
        match j, hj with
        | 0, hj => rw [slot4_zero, ← Option.some.inj hj, y5 b b2 (ne_of_toNat (by omega))]; exact y2
        | 1, hj => rw [← Option.some.inj hj]; exact y4
        | j + 2, hj => exact nomatch hj⟩
      show wp ((Nm.l_mk_app C (I7.V cn) b 2).call _ _) _ _ _
      rw [← cv.2]
      refine wp_call ((mk_app_eng (s := St.dec ⟨m4, t2.clock, t2.ffi⟩) (more := [xv, v]) (p := b) hV n4.dec.pre cv.1 (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact g4
        · exact av.1) hargs b1).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ t3 ⟨v', f3, J3, ty3, ⟨g5, g6, rfl⟩, k3⟩
      have n5 := n4.dec.step k3
      have q2 := Nat.lt_of_lt_of_le o1.2 k2.grow.vals
      refine wp_pure ⟨i, v', f3, J3, ty3, u1, u2, u3, u4, u5, by omega, ?_, g6, ?_, ((hle.trans k1.le).trans k2.le).trans k3.le, ⟨ho.1, Nat.lt_of_lt_of_le q2 k3.grow.vals⟩,
        ⟨hc.1, Nat.lt_of_lt_of_le cv.1.2 k3.grow.vals⟩, by rw [k3.ext.V _ q2, k2.ext.V _ o1.2, ← eo1], by rw [k3.ext.V _ cv.1.2, cv.2], n5⟩
      · rw [← ei, cv.2]; rfl
      · rw [litGo_drop hz]
        exact ebind_ok.mpr ⟨(v, f0), hgo, ebind_ok.mpr ⟨(li, f1), g1, ebind_ok.mpr ⟨(xv, f2), g3, g5⟩⟩⟩
  · rintro vs s8 ⟨_, v, fs', I', ty', e1, e2, rfl, hv, hgo, hm⟩
    rw [e1, e2]
    refine wp_upd (m := upd1 s8.mem GSS b) (by show st64 C s8.mem GSS b = _; rw [st64_upd1, ite_eq_left hm.pre.ss.2]) (wp_pure ⟨v, fs', I', ty', ⟨?_, hv, rfl⟩, hm.pop hV hb⟩)
    exact ebind_ok.mpr ⟨(l0, fs1), r1, ebind_ok.mpr ⟨(et, fs2), r2, ebind_ok.mpr ⟨(ni, fs3), r3, ebind_ok.mpr ⟨(acc0, fs4), r4, ebind_ok.mpr ⟨(co, fs5), r5,
      ebind_ok.mpr ⟨(cn, fs6), r6, ebind_ok.mpr ⟨(o, fs7), r7, hgo⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`byte_lit_data`**. -/
theorem byte_lit_data_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {x : Nat} {l : List Nat} (hl : fs.atoms.litR 5 x) (hL : LitL fs.atoms 5 x l) :
    wp (Nm.l_byte_lit_data C (nw x)) (fun y s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => byteData litOps fs.cfg l fs = .ok (v, fs') ∧ VOK fs' v ∧ y = I'.V v) s') X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hb := h.top
  have b1 := hb.lo; have b2 := hb.al
  obtain ⟨c1, c2⟩ := (hG h.tab).u8
  obtain ⟨d1, d2⟩ := (hG h.tab).u8o
  dsimp only [Nm.l_byte_lit_data, Nm.s_byte_lit_data]
  refine wp_ev (a := nw fs.cfg.uint8) (by exact c1) (wp_ev (a := nw fs.cfg.uint8OfNat) (by exact d1) (wp_retS (wp_call ((lit_list_eng (s := s.dec) hV hG hB hBl hS h.dec c2 d2 hl hL).imp ?_
    fun _ _ _ x => wp_throw x))))
  rintro _ s1 ⟨lv, fs1, I1, ty1, ⟨r1, v1, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  refine wp_ev (a := b) (by exact st1.pre.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun q => ?_)
  have hbS : b.toNat ≤ 148176367616 := by rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at q; omega
  clear q c1 c2 d1 d2
  have b8 : (b + 8).toNat = b.toNat + 8 := addK b 8 (by omega)
  have b4 : (b + 4).toNat = b.toNat + 4 := addK b 4 (by omega)
  obtain ⟨u1, hm1⟩ := (EMid.refl st1.pre).room hV (b2 := b + 8) ⟨by omega, by omega, by omega⟩ (by omega)
  refine wp_upd (m := upd1 s1.mem GSS (b + 8)) (by exact u1) ?_
  obtain ⟨m2, w1, hm2, w2, -⟩ := hm1.wr hV (p := b) (w := 0) b2 (Nat.le_refl _) b1 (by omega) (by decide)
  refine wp_upd (m := m2) (by exact w1) (wp_popS (wp_call ((zero_list_eng (s := St.dec ⟨m2, s1.clock, s1.ffi⟩) hV hm2.pre.dec (p := b)
    ⟨b2, by show _ + 4 * 1 < _; omega, fun j y hj => ?_⟩ b1 (by omega)).imp ?_ fun _ _ _ x => wp_throw x)))
  · cases j with
    | zero => rw [slot4_zero, ← Option.some.inj hj]; exact w2
    | succ j => exact nomatch hj
  rintro _ s2 ⟨l0, a2, ty2, r2, rfl, l32, lnl, st2⟩
  have hm3 := hm2.dec.step st2
  generalize hf1 : ({ fs1 with atoms := a2 } : NM.L2.State) = fs2 at r2 st2 hm3
  have lnl : l0 < fs2.atoms.nls := by rw [← hf1]; exact lnl
  obtain ⟨c1, c2⟩ := (hG hm3.pre.tab).u8
  rw [hm3.le.cfg, st1.le.cfg] at c1 c2
  refine wp_ev (a := nw fs.cfg.uint8) (by exact c1) (wp_popS (wp_call ((mk_const_eng (s := s2.dec) (ls := 0) hV hm3.pre.dec c2 hm3.pre.wf.atoms.nls (by decide)).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro _ s3 ⟨u8, fs3, I3, ty3, ⟨r3, v3, -, rfl⟩, st3⟩
  have hm4 := hm3.dec.step st3
  obtain ⟨c1, c2⟩ := (hG hm4.pre.tab).amk
  rw [hm4.le.cfg, st1.le.cfg] at c1 c2
  refine wp_ev (a := nw fs.cfg.arrayMk) (by exact c1) (wp_popS (wp_call ((mk_const_eng (s := s3.dec) (ls := l0) hV hm4.pre.dec c2 (Nat.lt_of_lt_of_le lnl st3.le.atoms.nls) l32).imp ?_
    fun _ _ _ x => wp_throw x)))
  rintro _ s4 ⟨mk, fs4, I4, ty4, ⟨r4, v4, -, rfl⟩, st4⟩
  have hm5 := hm4.dec.step st4
  have uv : VOK fs4 u8 ∧ I4.V u8 = I3.V u8 := ⟨⟨v3.1, Nat.lt_of_lt_of_le v3.2 st4.grow.vals⟩, st4.ext.V _ v3.2⟩
  have lv' : VOK fs4 lv ∧ I4.V lv = I1.V lv := ⟨⟨v1.1, Nat.lt_of_lt_of_le v1.2 hm5.grow.vals⟩, hm5.ext.V _ v1.2⟩
  obtain ⟨m3, y1, n3, y2, -⟩ := hm5.wr hV (p := b) (w := I4.V u8) b2 (Nat.le_refl _) b1 (by omega) (hm5.pre.vlt uv.1)
  obtain ⟨m4, y3, n4, y4, y5⟩ := n3.wr hV (p := b + 4) (w := I4.V lv) (by omega) (by omega) b1 (by omega) (n3.pre.vlt lv'.1)
  refine wp_upd (m := m3) (by rw [← uv.2]; exact y1) (wp_upd (m := m4) (by rw [← lv'.2]; exact y3) (wp_popS ?_))
  have hargs : ArgsAt C m4 b ([u8, lv].map I4.V) := ⟨b2, by show _ + 4 * 2 < _; omega, fun j y hj => by
    match j, hj with
    | 0, hj => rw [slot4_zero, ← Option.some.inj hj, y5 b b2 (ne_of_toNat (by omega))]; exact y2
    | 1, hj => rw [← Option.some.inj hj]; exact y4
    | j + 2, hj => exact nomatch hj⟩
  refine wp_call ((mk_app_eng (s := St.dec ⟨m4, s4.clock, s4.ffi⟩) (more := [u8, lv]) (p := b) hV n4.dec.pre v4 (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact uv.1
    · exact lv'.1) hargs b1).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s5 ⟨r, fs5, I5, ty5, ⟨g5, g6, rfl⟩, k5⟩
  have n5 := n4.dec.step k5
  refine wp_upd (m := upd1 s5.mem GSS b) (by show st64 C s5.mem GSS b = _; rw [st64_upd1, ite_eq_left n5.pre.ss.2]) (wp_pure ⟨r, fs5, I5, ty5, ⟨?_, g6, rfl⟩, st1.trans (n5.pop hV hb)⟩)
  exact ebind_ok.mpr ⟨(lv, fs1), r1, ebind_ok.mpr ⟨(l0, fs2), r2, ebind_ok.mpr ⟨(u8, fs3), r3, ebind_ok.mpr ⟨(mk, fs4), r4, g5⟩⟩⟩⟩

/-- **`str_lit_of_list`**. -/
theorem str_lit_of_list_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {x : Nat} {l : List Nat} (hl : fs.atoms.litR 4 x) (hL : LitL fs.atoms 4 x l) :
    wp (Nm.l_str_lit_of_list C (nw x)) (fun y s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => NM.L2.strBuild litOps fs.cfg l fs = .ok (v, fs') ∧ VOK fs' v ∧ y = I'.V v) s') X s := by
  obtain ⟨c1, c2⟩ := (hG h.tab).chr
  obtain ⟨d1, d2⟩ := (hG h.tab).chrO
  dsimp only [Nm.l_str_lit_of_list, Nm.s_str_lit_of_list]
  refine wp_ev (a := nw fs.cfg.charC) (by exact c1) (wp_ev (a := nw fs.cfg.charOfNat) (by exact d1) (wp_retS (wp_call ((lit_list_eng (s := s.dec) hV hG hB hBl hS h.dec c2 d2 hl hL).imp ?_
    fun _ _ _ x => wp_throw x))))
  rintro _ s1 ⟨lv, fs1, I1, ty1, ⟨r1, v1, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  obtain ⟨c1, c2⟩ := (hG st1.pre.tab).strO
  rw [st1.le.cfg] at c1 c2
  refine wp_ev (a := nw fs.cfg.strOfList) (by exact c1) (wp_popS (wp_call ((mk_const_eng (s := s1.dec) (ls := 0) hV st1.pre.dec c2 st1.pre.wf.atoms.nls (by decide)).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro _ s2 ⟨o, fs2, I2, ty2, ⟨r2, v2, -, rfl⟩, st2⟩
  rw [← st2.ext.V lv v1.2]
  refine wp_popS (wp_call ((mk_app1_eng (s := s2.dec) hV st2.pre.dec v2 ⟨v1.1, Nat.lt_of_lt_of_le v1.2 st2.grow.vals⟩).imp ?_ fun _ _ _ x => wp_throw x))
  intro z s3 hr
  refine wp_pure (ERes.after (st1.trans st2) (hr.imp ?_))
  rintro v fs' I' ⟨q1, q2, q3⟩
  exact ⟨ebind_ok.mpr ⟨(lv, fs1), r1, ebind_ok.mpr ⟨(o, fs2), r2, q1⟩⟩, q2, q3⟩
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.lit_list_eng
#print axioms ConPanqueque.Lift.Lit.byte_lit_data_eng
#print axioms ConPanqueque.Lift.Lit.str_lit_of_list_eng
