import ConPanqueque.Lift.Checker.ScInit

/-!
# the seven functions of the start (`boot_wp`)

**`boot_wp`**: from a memory with nothing in it but the texts and their lengths, the seven functions that `run` calls first.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Nothing in the table space. -/
theorem Blank.virgin {m : W → W} (h : Blank m) {p : W} (h1 : 86973087744 ≤ p.toNat) (hp : tabP m = p) : Virgin m p :=
  ⟨hp, fun a a1 a2 a3 => h a a1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem lvlTabs_num : ∀ t ∈ lvlTabs, t.Good ∧ 153545080832 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 172335562752 := by decide

theorem xpTabs_num : ∀ t ∈ xoNT ++ pnNT, t.Good ∧ ((68719482176 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482752) ∨ (68719483712 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719483776)) := by decide
theorem xoNT_num : ∀ t ∈ xoNT, t.Good ∧ 68719482176 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482496 ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 226427404288 := by decide
theorem pnNT_num : ∀ t ∈ pnNT, t.Good ∧ ((68719482496 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482752) ∨ (68719483712 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719483776)) := by decide

theorem lvlOwn_num {q : W} (h : LvlOwn q) : LbW q ∨ LatW0 q := by
  unfold LvlOwn at h; unfold LbW LatW0; omega

theorem FeJ.re {m0 m0' m : W → W} (h : FeJ C m0 m) (e1 : m0 68719476736 = m0' 68719476736) (e2 : m0 68719478784 = m0' 68719478784) : FeJ C m0' m :=
  { h with l1 := by rw [← e1]; exact h.l1, l2 := by rw [← e2]; exact h.l2, fin := by rw [← e1]; exact h.fin }

theorem lvl_num {q : W} (h : LvOwn q ∨ LsOwn q ∨ IOwn q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481024) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 165356240896) := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e5 : nINST.d.toNat = 68719480960 := rfl
  have e6 : nINST.p.toNat = 163208757248 := rfl
  unfold LvOwn LsOwn IOwn T64.Own T8.Own at h
  rw [e1, e2, e3, e4, e5, e6] at h; omega

/-- The cells of the engine that `nm_init` leaves. -/
theorem init_lo {q : W} (h1 : 68719477760 ≤ q.toNat) (h2 : q.toNat < 68719477944) (h3 : ¬ Region.isCtr q) (h4 : q.toNat ≠ 68719477936) (h6 : q.toNat ≠ 68719477808) : ¬ InitOwn q := by
  rintro (h | h | h | h | h | h | h)
  · rw [h] at h1; exact absurd h1 (by decide)
  · omega
  · omega
  · omega
  · omega
  · exact (regOwn_lo h h1 h2).elim h3 h4
  · have := Big.bigOwn_range h; omega

set_option maxHeartbeats 4000000 in
/-- **The seven functions of the start.** -/
theorem boot_wp (hA : DomAll C) (hS : Start.DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h0 : Blank s.mem) (hTB : tabP s.mem = 153545080832) (hf : DropOk s.ffi relName) (hst : KeepOk s.ffi Region.statName) (hhu : KeepOk s.ffi hugeName)
    {k : List W → PM σ SR} {Q : SR → St σ → Prop} (hK : ∀ s', Boot C s.mem s.ffi s' → wp (k []) Q X s') :
    wp (((Nm.l_lvl_init C).call (fun _ => PM.pure (SR.norm [])) PM.throw).seqS fun x => ((Nm.l_bg_init C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => ((Nm.l_fe_init C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
      ((Nm.l_nm_init C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => ((Nm.l_xo_init C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => ((Nm.l_pin_tabs C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        ((Nm.l_sc_init C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS k) Q X s := by
  have hC := DomAll.reg hA
  have z : ∀ q : W, q.toNat % 8 = 0 → 2 ^ 30 ≤ q.toNat → q.toNat < 335007449088 → ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → q.toNat ≠ 68719476736 → q.toNat ≠ 68719478784 → q.toNat ≠ 68719477960 → ¬ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912) → s.mem q = 0 := h0
  -- the levels
  refine T64.seq_call ((lvl_init_wp hC (hA _ (by decide) (by decide) (by decide)) (h0.virgin (by decide) hTB) (s := s.dec)).imp ?_ fun _ _ _ x => x)
  rintro _ s1 ⟨f1, L1, v1, o1, w1⟩
  have w1 : s1.mem 86973087752 = 512 := w1 (z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have o1 : ∀ q, ¬ LvlOwn q → s1.mem q = s.mem q := o1
  -- the big numbers
  refine T64.seq_call ((bg_init_wp hC (s := s1.dec) v1).imp ?_ fun _ _ _ x => x)
  rintro _ s2 ⟨f2, b1, b2, b3, v2, o2⟩
  have o2 : ∀ a : W, a.toNat ≠ 68719478032 → a.toNat ≠ 68719478040 → a.toNat ≠ 68719476832 → ¬ (68719482048 ≤ a.toNat ∧ a.toNat < 68719482112) → s2.mem a = s1.mem a := o2
  have o12 : ∀ q, ¬ LbW q → ¬ LatW0 q → s2.mem q = s.mem q := fun q q1 q2 =>
    (o2 q (fun c => q2 (by unfold LatW0; omega)) (fun c => q2 (by unfold LatW0; omega)) (fun c => q2 (by unfold LatW0; omega)) fun c => q2 (by unfold LatW0; omega)).trans (o1 q fun c => (lvlOwn_num c).elim q1 q2)
  -- the front end
  refine T64.seq_call (fe_init_wp hA hX (s := s2.dec) (hf.same (f1.trans f2)) v2 ?_ ?_ fun s3 h3 => ?_)
  · exact (o12 _ (by unfold LbW; decide) (by unfold LatW0; decide)).trans (z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact fun q q0 q1 q2 => (o12 q (by unfold LbW; omega) (by unfold LatW0; omega)).trans (z _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have o3 : ∀ q, ¬ FeW q → s3.mem q = s2.mem q := h3.same
  have f3 : SameF s.ffi s3.ffi := (f1.trans f2).trans h3.ffi
  -- the engine
  have t1 : ∀ t ∈ lvlTabs, Fresh' C s3.mem t := fun t ht => by
    obtain ⟨g, d⟩ := lvlTabs_desc t ht
    obtain ⟨-, p1, p2⟩ := lvlTabs_num t ht
    exact (L1.tabs t ht).frame hC g fun a ha => (o3 a fun c => by have := c.num; omega).trans (o2 a (by omega) (by omega) (by omega) (by omega))
  have k3 : Big.Kept C (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 (fun _ => none) s3.mem := by
    refine (kept_start (m := s2.mem) b1 b2 ?_ b3).frame hC fun a ha => o3 a fun c => ?_
    · exact ((o2 _ (by decide) (by decide) (by decide) (by decide)).trans (o1 _ (by unfold LvlOwn; decide))).trans (z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have := c.num; have := Big.bigOwn_range ha; omega
  have z3 : ∀ q : W, q.toNat % 8 = 0 → ¬ LvlOwn q → ¬ FeW q → 148176371712 ≤ q.toNat → q.toNat < 148178599936 → s3.mem q = 0 := fun q q0 q1 q2 q3 q4 =>
    (o3 q q2).trans ((o2 q (by omega) (by omega) (by omega) (by omega)).trans ((o1 q q1).trans (z q q0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))
  have hcach : Region.Cach s3.mem := ⟨fun j hj => by
      have e := Region.lcb_toNat (j := j) (by omega)
      exact z3 _ (by omega) (fun c => by unfold LvlOwn at c; omega) (fun c => by have := c.num; omega) (by omega) (by omega), fun j hj => by
      have e := Region.frcb_toNat (j := 2 * j) (by omega)
      exact z3 _ (by omega) (fun c => by unfold LvlOwn at c; omega) (fun c => by have := c.num; omega) (by omega) (by omega)⟩
  refine T64.seq_call ((nm_init_wp (s := s3.dec) hC hA.domB hS h3.virgin hcach ⟨_, t1 nLINST (by decide)⟩ ⟨_, t1 nLSINST (by decide)⟩ k3 (hf.same f3) (hst.same f3) (hhu.same f3) hX).imp ?_ fun _ _ _ x => x)
  rintro _ s4 ⟨f4, h4, k4, o4⟩
  have o4 : ∀ q, ¬ InitOwn q → s4.mem q = s3.mem q := o4
  -- the last tables
  refine T64.seq_call (xo_init_wp hA (s := s4.dec) h4.virgin fun s5 h5 => ?_)
  refine T64.seq_call (pin_tabs_wp hA (s := s5.dec) h5.virgin fun s6 h6 => ?_)
  have o5 : ∀ q : W, q.toNat ≠ 68719478272 → q.toNat ≠ 68719478280 → q.toNat ≠ 68719476832 → ¬ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482496) → s5.mem q = s4.mem q := fun q q1 q2 q3 q4 =>
    (h5.out q (ne_of_toNat q3) fun t ht c => by obtain ⟨-, d1, d2, -⟩ := xoNT_num t ht; omega).trans ((upd1_ne _ _ (ne_of_toNat q2)).trans (upd1_ne _ _ (ne_of_toNat q1)))
  have o60 : ∀ q : W, q.toNat ≠ 68719476832 → ¬ (68719482496 ≤ q.toNat ∧ q.toNat < 68719482752) → ¬ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) → s6.mem q = s5.mem q := fun q q1 q2 q3 =>
    h6.out q (ne_of_toNat q1) fun t ht c => by obtain ⟨-, d1⟩ := pnNT_num t ht; omega
  have o460 : ∀ q : W, q.toNat ≠ 68719478272 → q.toNat ≠ 68719478280 → q.toNat ≠ 68719476832 → ¬ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482752) → ¬ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) → s6.mem q = s4.mem q := fun q q1 q2 q3 q4 q5 =>
    (o60 q q3 (by omega) q5).trans (o5 q q1 q2 q3 (by omega))
  have f6 : SameF s.ffi s6.ffi := (f3.trans f4).trans (h5.same.trans h6.same)
  refine T64.seq_call (sc_init_wp hA (s := s6.dec) h6.virgin (fun k k1 k2 k3 => ?_) (hf.same f6) (hhu.same f6) fun s7 f7 c7 o7 => hK s7 ?_)
  · have e := Sh.nw64 k1
    generalize nw k = q at e
    unfold Lit.CoreW at k3
    rw [← e] at k2 k3
    have n0 : ¬ LbW q := by unfold LbW; omega
    have n1 : ¬ LatW0 q := by unfold LatW0; omega
    exact (o460 q (by omega) (by omega) (by omega) (by omega) (by omega)).trans ((o4 q fun c => n1 (initOwn_lat c)).trans ((o3 q fun c => by have := c.num; omega).trans ((o12 q n0 n1).trans
      (z q k2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))
  have o7 : ∀ q : W, ¬ ScW q → q ≠ TABP → s7.mem q = s6.mem q := o7
  have o6 : ∀ q : W, q.toNat ≠ 68719476832 → ¬ (68719482496 ≤ q.toNat ∧ q.toNat < 68719482752) → ¬ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) → ¬ ScW q → s7.mem q = s5.mem q := fun q q1 q2 q3 q4 =>
    (o7 q q4 (ne_of_toNat q1)).trans (o60 q q1 q2 q3)
  have o46 : ∀ q : W, q.toNat ≠ 68719478272 → q.toNat ≠ 68719478280 → q.toNat ≠ 68719476832 → ¬ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482752) → ¬ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) → ¬ ScW q → s7.mem q = s4.mem q := fun q q1 q2 q3 q4 q5 q6 =>
    (o7 q q6 (ne_of_toNat q3)).trans (o460 q q1 q2 q3 q4 q5)
  have o36 : ∀ q, ¬ LatW q → s7.mem q = s3.mem q := fun q hq =>
    (o46 q (fun c => hq (by unfold LatW LatW0 ScW; omega)) (fun c => hq (by unfold LatW LatW0 ScW; omega)) (fun c => hq (by unfold LatW LatW0 ScW; omega)) (fun c => hq (by unfold LatW LatW0 ScW; omega)) (fun c => hq (by unfold LatW LatW0 ScW; omega)) fun c => hq (.inr c)).trans (o4 q fun c => hq (.inl (initOwn_lat c)))
  have o26 : ∀ q, ¬ LatW q → ¬ FeW q → s7.mem q = s2.mem q := fun q q1 q2 => (o36 q q1).trans (o3 q q2)
  have o16 : ∀ q, ¬ LatW q → ¬ FeW q → s7.mem q = s1.mem q := fun q q1 q2 => (o26 q q1 q2).trans
    (o2 q (fun c => q1 (by unfold LatW LatW0 ScW; omega)) (fun c => q1 (by unfold LatW LatW0 ScW; omega)) (fun c => q1 (by unfold LatW LatW0 ScW; omega)) fun c => q1 (by unfold LatW LatW0 ScW; omega))
  have z2 : ∀ q : W, ¬ LbW q → ¬ LatW q → 86973087744 ≤ q.toNat → q.toNat < 335007449088 → q.toNat % 8 = 0 → ¬ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912) → s2.mem q = 0 := fun q q1 q2 q3 q4 q5 q6 => (o12 q q1 fun c => q2 (.inl c)).trans (z q q5 (by omega) q4 (by omega) (by omega) (by omega) (by omega) q6)
  refine ⟨(h3.later hA ?_ ?_ o36).re ((o12 _ (by unfold LbW; decide) (by unfold LatW0; decide))) ((o12 _ (by unfold LbW; decide) (by unfold LatW0; decide))), fun name hn lit => ?_, k4.frame hC fun q hq => ?_, ?_, ⟨s3.mem, h4.post.quiet hC fun q hq => ?_, ⟨?_, fun c hc => ?_⟩, fun c hc => ?_⟩, h4.tyt.frame (lay16 hC (d := 68719481408) (p := 188175351808) (cap := 28) (by decide)) fun q hq => ?_, (o46 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ScW; decide)).trans h4.tyb, ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_, fun q q1 q2 q3 => ?_, f6.trans f7, c7⟩
  · exact (o12 _ (by unfold LbW; decide) (by unfold LatW0; decide)).trans (z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (o12 _ (by unfold LbW; decide) (by unfold LatW0; decide)).trans (z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have zz : ∀ a : W, ¬ LvlOwn a → a.toNat % 8 = 0 → 86973087744 ≤ a.toNat → a.toNat < 94489280512 → s1.mem a = 0 := fun a a1 a2 a3 a4 => (o1 a a1).trans (z a a2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have R1 := Reps.start hA.domL L1 (zz _ (by unfold LvlOwn; decide) (by decide) (by decide) (by decide)) w1 (zz _ (by unfold LvlOwn; decide) (by decide) (by decide) (by decide)) (zz _ (by unfold LvlOwn; decide) (by decide) (by decide) (by decide)) hn lit
    have g2 : T64.Group C [Region.tLINST, Region.tLSINST] := ⟨fun t ht => (Region.allTabs_group hC).lay t (by revert t; decide), fun t ht u hu => (Region.allTabs_group hC).sep t (by revert t; decide) u (by revert u; decide)⟩
    have on : ∀ a, T64.OwnL [Region.tLINST, Region.tLSINST] a → (68719481024 ≤ a.toNat ∧ a.toNat < 68719481152) ∨ (167503724544 ≤ a.toNat ∧ a.toNat < 171798691840) := fun a ⟨t, ht, h⟩ => by
      have go : ∀ t ∈ [Region.tLINST, Region.tLSINST], 68719481024 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719481152 ∧ 167503724544 ≤ t.p.toNat ∧ t.p.toNat + 32 * 2 ^ t.cap ≤ 171798691840 := by decide
      have := go t ht
      unfold T64.Tb.own T64.Own at h; omega
    have at' : ∀ q, (LvOwn q ∨ LsOwn q ∨ IOwn q) → s7.mem q = s1.mem q := fun q hq => by
      have n := lvl_num hq
      obtain ⟨r1, r2⟩ := atom_sep (q := q) (hq.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h)))
      refine (o46 q (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold ScW; omega)).trans ((o4 q ?_).trans ((o3 q fun c => by have := c.num; omega).trans (o2 q (by omega) (by omega) (by omega) (by omega))))
      rintro (h | h | h | h | h | h | h)
      · rw [h] at n; exact absurd n (by decide)
      · omega
      · omega
      · omega
      · omega
      · exact r1 h
      · exact r2 h
    refine Stores.Reps.reset hA.domL R1 ?_ (fun q hq => at' q (.inl hq)) (fun q hq => at' q (.inr (.inl hq))) fun q hq => at' q (.inr (.inr hq))
    refine (T64.Kept0.of_eq (m := s3.mem) g2 fun a ha => ?_).trans (T64.Kept0.trans h4.post.old (.of_eq g2 fun a ha => ?_))
    · have := on a ha; exact (o3 a fun c => by have := c.num; omega).trans (o2 a (by omega) (by omega) (by omega) (by omega))
    · have := on a ha; exact o46 a (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold ScW; omega)
  · have := Big.bigOwn_range hq; exact o46 q (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold ScW; omega)
  · exact (o46 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ScW; decide)).trans ((o4 _ (init_lo (by decide) (by decide) (by unfold Region.isCtr; decide) (by decide) (by decide))).trans
      ((o3 _ fun c => absurd c.num (by decide)).trans ((o2 _ (by decide) (by decide) (by decide) (by decide)).trans L1.ss)))
  · have := regOwn_num hq; exact o46 q (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold ScW; omega)
  · have e : s3.mem GEP = 0 := (o3 _ fun c => absurd c.num (by decide)).trans ((o2 _ (by decide) (by decide) (by decide) (by decide)).trans ((o1 _ (by unfold LvlOwn; decide)).trans (z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
    rw [e]; decide
  · have ec := KVE_toNat hc
    have e : s3.mem (KVE c) = 0 := (o3 _ fun c => by have := c.num; omega).trans (z2 _ (by unfold LbW; omega) (by unfold LatW LatW0 ScW; omega) (by omega) (by omega) (by omega) (by omega))
    rw [e]; exact Nat.lt_of_lt_of_le (by decide : (0 : W).toNat < 2 ^ 32) (Nat.le_add_left _ _)
  · have ec := KVE_toNat hc
    exact o36 _ (by unfold LatW LatW0 ScW; omega)
  · unfold T64.Own at hq
    rw [show (68719481408 : W).toNat = 68719481408 from rfl, show (188175351808 : W).toNat = 188175351808 from rfl] at hq
    exact o46 q (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold ScW; omega)
  · exact (o46 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ScW; decide)).trans h4.cheap
  · exact (o46 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold ScW; decide)).trans ((o4 _ (init_lo (by decide) (by decide) (by unfold Region.isCtr; decide) (by decide) (by decide))).trans
      ((o3 _ fun c => absurd c.num (by decide)).trans ((o2 _ (by decide) (by decide) (by decide) (by decide)).trans L1.lnfp)))
  · have go : ∀ t ∈ [nLVEQ, nLVNF], t ∈ lvlTabs ∧ t.Good ∧ ((68719481152 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719481216) ∨ (68719481984 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482048)) ∧
        ((165356240896 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 167503724544) ∨ (171798691840 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 172335562752)) := by decide
    obtain ⟨g1, g2, g3, g4⟩ := go t ht
    exact (t1 t g1).frame hC g2 fun a ha => o36 a (by unfold LatW LatW0 ScW; omega)
  · rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨g, d1, d2, d3⟩ := xoNT_num t ht
      obtain ⟨-, -, -, g4, -⟩ := g
      exact (h5.fresh t ht).frame hC (xoNT_num t ht).1 fun a ha => o6 a (by omega) (by omega) (by omega) (by unfold ScW; omega)
    · obtain ⟨g, d1⟩ := pnNT_num t ht
      have p1 : 226427404288 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 227903799296 := by revert t; decide
      exact (h6.fresh t ht).frame hC g fun a ha => o7 a (by unfold ScW; omega) (ne_of_toNat (by show a.toNat ≠ 68719476832; omega))
  · refine (o6 _ (by decide) (by decide) (by decide) (by unfold ScW; decide)).trans ((h5.out _ (by decide) (by decide)).trans ?_)
    exact (upd1_ne _ _ (by decide)).trans (upd1_self _ _ _)
  · refine (o6 _ (by decide) (by decide) (by decide) (by unfold ScW; decide)).trans ((h5.out _ (by decide) (by decide)).trans ?_)
    exact upd1_self _ _ _
  · exact (o26 q q3 q2).trans (o12 q q1 fun c => q3 (.inl c))

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.boot_wp
