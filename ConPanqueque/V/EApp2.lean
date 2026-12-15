import ConPanqueque.V.EVar
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Interning `app f a`, in the shared-remainder style, with packed keys

The node through `eBin2` (the generic two-child intern) at kind 13 with wide handles; its tail
`eRestApp` is `eRest` with the app tiers' packed-key intern (`internTwoA`, `V/KA.lean`).
-/

namespace ConPanqueque.V

def eRestApp (E1 : ExpHOL 64) (k w : Nat) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle))
  (.seq (.assign .local lOn (.load .one (vv lFl)))
  (.seq (.assign .local lPg (descK k 0))
  (.seq (.assign .local lSg (descK k 1))
  (.seq (.assign .local lK (vv lKb))
  (.seq (.assign .local lL (.const (BitVec.ofNat 64 w)))
    (internTwoA E1))))))

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem tailW_spec (u : PanSemStateFiniteExact 64 σ) (L : Layout) (k : Nat) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = L.base k 0 + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = L.base k 1 + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (hicap : ∀ tier, tier < 2 → (L.geo k tier).cap ≤ icap)
    (P Sc : Tbl α ι δ) (on sk : Bool) (x : α) (d : δ) (KB : BitVec 64)
    (hP : TabAtW u L k 0 enc dW P mkP) (hS : TabAtW u L k 1 enc dW Sc mkS) (h2 : ∀ y, (enc y).length = 2)
    (hpow : ∀ tier, tier < 2 → (L.geo k tier).n = 2 ^ (L.geo k tier).b ∧ (L.geo k tier).b ≤ 56)
    (hdis : ∀ c, inR (L.geo k 0) c → ¬ inR (L.geo k 1) c)
    (hdsc : ∀ tier m, tier < 2 → m < 8 → ¬ inR (L.geo k 0) (descAddr L k tier + BitVec.ofNat 64 (8 * m)) ∧
      ¬ inR (L.geo k 1) (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hK : Words u KB (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR (L.geo k 0) (KB + BitVec.ofNat 64 (8 * i)) ∧
      ¬ inR (L.geo k 1) (KB + BitVec.ofNat 64 (8 * i)))
    (E1 : ExpHOL 64) (dfv dav : BitVec 64)
    (hin : InputsA u KB (enc x).length (dW d).2 dfv dav) (hE1 : EOK (σ := σ) E1 dfv dav (dW d).1)
    (hpg : u.locals.lookup lPg = some (.val (.word (descAddr L k 0))))
    (hsg : u.locals.lookup lSg = some (.val (.word (descAddr L k 1))))
    (hon : u.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : u.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) :
    Stop (evaluateHOLFiniteState u (internTwoA E1)).1 ∨
      ((evaluateHOLFiniteState u (internTwoA E1)).1 =
          some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
        TabAtW (evaluateHOLFiniteState u (internTwoA E1)).2 L k 0 enc dW (twoTier P Sc on sk x d mkP mkS).1 mkP ∧
        TabAtW (evaluateHOLFiniteState u (internTwoA E1)).2 L k 1 enc dW (twoTier P Sc on sk x d mkP mkS).2.1 mkS ∧
        (evaluateHOLFiniteState u (internTwoA E1)).2.code = u.code ∧
        (evaluateHOLFiniteState u (internTwoA E1)).2.globals = u.globals ∧
        (evaluateHOLFiniteState u (internTwoA E1)).2.memaddrs = u.memaddrs ∧
        (evaluateHOLFiniteState u (internTwoA E1)).2.topAddr = u.topAddr ∧
        ∀ c, ¬ inR (L.geo k 0) c → ¬ inR (L.geo k 1) c → (evaluateHOLFiniteState u (internTwoA E1)).2.memory c = u.memory c) := by
  obtain ⟨⟨hD0, hc0, rp, dp, sp, hup, hP'⟩, hKW0⟩ := hP
  obtain ⟨⟨hD1, hc1, rs, ds, ss, hus, hS'⟩, hKW1⟩ := hS
  rcases internTwoA_spec u enc dW hwd mkP mkS (L.base k 0) (L.base k 1) icap hmkP hmkS hinj P Sc (L.geo k 0) (L.geo k 1)
      rp dp sp hup rs ds ss hus on sk x d KB (descAddr L k 0) (descAddr L k 1)
      (hpow 0 (by decide)).1 (hpow 0 (by decide)).2 hc0 (hicap 0 (by decide))
      (hpow 1 (by decide)).1 (hpow 1 (by decide)).2 hc1 (hicap 1 (by decide)) hP' hS' hD0 hD1 hdis hK hKl hKout E1 dfv dav hin hE1
      hpg hsg hon hsk h2 hKW0 hKW1 with
    hs | ⟨hr, ⟨rp', dp', sp', hup', hP2⟩, ⟨rs', ds', ss', hus', hS2⟩, c3, g3, d3, ta3, fr3, k0', k1'⟩
  · exact Or.inl hs
  have dsc : ∀ tier, tier < 2 → ∀ m, m < 8 →
      (evaluateHOLFiniteState u (internTwoA E1)).2.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
        u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) := fun tier ht m hm =>
    fr3 _ (hdsc tier m ht hm).1 (hdsc tier m ht hm).2
  exact Or.inr ⟨hr, ⟨⟨fun m hm => by rw [d3, dsc 0 (by decide) m hm]; exact hD0 m hm, hc0, rp', dp', sp', hup', hP2⟩, k0'⟩,
    ⟨⟨fun m hm => by rw [d3, dsc 1 (by decide) m hm]; exact hD1 m hm, hc1, rs', ds', ss', hus', hS2⟩, k1'⟩,
    c3, g3, d3, ta3, fr3⟩


end

section
variable {σ : Type} {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem eRestApp_spec (t u : PanSemStateFiniteExact 64 σ) (L : Layout) (FLn FLl FLs FLe KB : BitVec 64) (w k : Nat)
    (st : EStore) (enc : α → List (BitVec 64)) (hinj : ∀ x y, enc x = enc y → x = y)
    (mkP mkS : Nat → EIdx) (icap : Nat)
    (hmkP : ∀ i, i < icap → Enc.idxW (mkP i) = L.base k 0 + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → Enc.idxW (mkS i) = L.base k 1 + BitVec.ofNat 64 i)
    (hicap : ∀ tier, tier < 2 → (L.geo k tier).cap ≤ icap)
    (P Sc : Tbl α EIdx UInt64) (sk : Bool) (x : α) (d : UInt64) (res : EStore × EIdx)
    (setK : Tbl α EIdx UInt64 → Tbl α EIdx UInt64 → EStore)
    (hres : res = (setK (twoTier P Sc st.scratchOn sk x d mkP mkS).1 (twoTier P Sc st.scratchOn sk x d mkP mkS).2.1,
      (twoTier P Sc st.scratchOn sk x d mkP mkS).2.2))
    (hlss : ∀ P' S', (setK P' S').lss = st.lss)
    (hset : ∀ (v v' : PanSemStateFiniteExact 64 σ) P' S', ERep v L FLe st → TabAtW v' L k 0 enc dWN P' mkP →
      TabAtW v' L k 1 enc dWN S' mkS → v'.memory FLe = v.memory FLe → v'.memaddrs = v.memaddrs →
      (∀ k' tier, 9 ≤ k' → k' < 19 → tier < 2 → k' ≠ k → Agree L FLe v v' k' tier) → ERep v' L FLe (setK P' S'))
    (hS : SepK L FLn FLl FLs FLe KB w k) (hk : 9 ≤ k) (hk19 : k < 19) (hwl : (enc x).length = w) (hw : w < 2 ^ 61)
    -- the prefix's end state
    (hR : SRep u L FLn FLl FLs FLe st)
    (hPa : TabAtW u L k 0 enc dWN P mkP) (hSa : TabAtW u L k 1 enc dWN Sc mkS) (h2 : ∀ y, (enc y).length = 2)
    (hK : Words u KB (enc x))
    (hm : ∀ c, (∀ j, j < w → c ≠ KB + BitVec.ofNat 64 (8 * j)) → u.memory c = t.memory c)
    (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals) (hta : u.topAddr = t.topAddr)
    (E1 : ExpHOL 64) (dfv dav : BitVec 64) (hE1 : EOK (σ := σ) E1 dfv dav (dWN d).1)
    (ldv : ∃ v, u.locals.lookup lDv = some (.val (.word v)))
    (ldf : u.locals.lookup (ofString "df") = some (.val (.word dfv)))
    (lda : u.locals.lookup (ofString "da") = some (.val (.word dav)))
    (ldv2 : u.locals.lookup lDv2 = some (.val (.word (dWN d).2)))
    (lsk : u.locals.lookup lSk = some (.val (.word (if sk then 1 else 0))))
    (lfle : u.locals.lookup lFle = some (.val (.word FLe)))
    (ldir : u.locals.lookup lDir = some (.val (.word L.DIR))) (lkb : u.locals.lookup lKb = some (.val (.word KB)))
    (hw5 : ∀ y, y ∈ [lFl, lOn, lPg, lSg, lK, lL] → ∃ w, u.locals.lookup y = some (.val (.word w))) :
    ERes t L FLn FLl FLs FLe KB w st res (evaluateHOLFiniteState u (eRestApp E1 k w)) := by
  obtain ⟨v0, ldv⟩ := ldv
  have W : ∀ y, y ∈ [lFl, lOn, lPg, lSg, lK, lL] → ∃ w, u.locals.lookup y = some (.val (.word w)) := hw5
  unfold eRestApp
  obtain ⟨wf, hwf⟩ := W lFl (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u lFl _ FLe wf (eval_vv u lFle _ lfle) hwf)]
  let u1 := setVarHOLFinite lFl (.val (.word FLe)) u
  have hld : @evalHOLExact 64 σ _ u1.toExact (fun x => Classical.propDecidable (u1.memaddrs x)) (.load .one (vv lFl)) =
      some (.val (.word (if st.scratchOn then 1 else 0))) := by
    rw [eval_load_word u1 _ _ (eval_vv u1 lFl _ (lookup_setVar_same _ _ _)) hR.e.fl.1]
    show some (ValueHOL.val (u.memory FLe)) = _; rw [hR.e.fl.2]
  obtain ⟨wo, hwo⟩ := W lOn (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u1 lOn _ _ wo hld (by lk [u1]; exact hwo))]
  let u2 := setVarHOLFinite lOn (.val (.word (if st.scratchOn then 1 else 0))) u1
  have dir2 : u2.locals.lookup lDir = some (.val (.word L.DIR)) := by lk [u2, u1]; exact ldir
  obtain ⟨wp, hwp⟩ := W lPg (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u2 lPg (descK k 0) (descAddr L k 0) wp
    (by unfold descK; exact eval_add2 u2 _ _ _ _ (eval_vv u2 lDir _ dir2) (eval_const u2 _)) (by lk [u2, u1]; exact hwp))]
  let u3 := setVarHOLFinite lPg (.val (.word (descAddr L k 0))) u2
  obtain ⟨wg, hwg⟩ := W lSg (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u3 lSg (descK k 1) (descAddr L k 1) wg
    (by unfold descK; exact eval_add2 u3 _ _ _ _ (eval_vv u3 lDir _ (by lk [u3]; exact dir2)) (eval_const u3 _))
    (by lk [u3, u2, u1]; exact hwg))]
  let u4 := setVarHOLFinite lSg (.val (.word (descAddr L k 1))) u3
  obtain ⟨wk, hwk⟩ := W lK (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u4 lK _ KB wk (eval_vv u4 lKb _ (by lk [u4, u3, u2, u1]; exact lkb))
    (by lk [u4, u3, u2, u1]; exact hwk))]
  let u5 := setVarHOLFinite lK (.val (.word KB)) u4
  obtain ⟨wl, hwl'⟩ := W lL (by decide)
  rw [seq_normal _ (ConsLoop.assign_local u5 lL _ (BitVec.ofNat 64 w) wl (eval_const u5 _) (by lk [u5, u4, u3, u2, u1]; exact hwl'))]
  let u6 := setVarHOLFinite lL (.val (.word (BitVec.ofNat 64 w))) u5
  have T := tailW_spec u6 L k enc dWN Enc.idxW mkP mkS icap hmkP hmkS hinj hicap P Sc st.scratchOn sk x d KB
    ⟨tabAt_eq hPa.1 rfl rfl, ka_congr hPa.2 (fun _ => rfl) rfl⟩ ⟨tabAt_eq hSa.1 rfl rfl, ka_congr hSa.2 (fun _ => rfl) rfl⟩ h2 hS.pow hS.dis (fun tier m ht hm => ⟨(hS.dsc k tier m hk19 ht hm).1, (hS.dsc k tier m hk19 ht hm).2.1⟩)
    hK (by rw [hwl]; exact hw) (fun i hi => ⟨hS.kbo i k 0 (by omega) hk19 (by decide), hS.kbo i k 1 (by omega) hk19 (by decide)⟩)
    E1 dfv dav ⟨by lk [u6, u5], by lk [u6]; try rw [hwl], ⟨v0, by lk [u6, u5, u4, u3, u2, u1]; exact ldv⟩,
      by lk [u6, u5, u4, u3, u2, u1]; exact ldv2, by lk [u6, u5, u4, u3, u2, u1]; exact ldf,
      by lk [u6, u5, u4, u3, u2, u1]; exact lda⟩ hE1
    (by lk [u6, u5, u4, u3]) (by lk [u6, u5, u4]) (by lk [u6, u5, u4, u3, u2]) (by lk [u6, u5, u4, u3, u2, u1]; exact lsk)
  rcases T with hs | ⟨hr, hP', hS', c3, g3, d3, ta3, fr3⟩
  · exact Or.inl hs
  have agO : ∀ k' tier, k' < 19 → tier < 2 → k' ≠ k → Agree L FLe u (evaluateHOLFiniteState u6 (internTwoA E1)).2 k' tier :=
    fun k' tier h1 h2 h4 => ⟨fun m hm => fr3 _ (hS.dsc k' tier m h1 h2 hm).1 (hS.dsc k' tier m h1 h2 hm).2.1,
      fun c hc => fr3 c (hS.oth k' tier c h1 h2 h4 hc).1 (hS.oth k' tier c h1 h2 h4 hc).2⟩
  have flF : ∀ F, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) →
      (evaluateHOLFiniteState u6 (internTwoA E1)).2.memory F = u.memory F := fun F hF =>
    fr3 F (hS.fls F hF).1 (hS.fls F hF).2.1
  rw [hres]
  refine Or.inr ⟨hr, ?_, c3.trans hc, g3.trans hg, d3.trans hd, ta3.trans hta, fun c h1 h2 => ?_⟩
  · refine low_frame hR ⟨flF _ (Or.inl rfl), flF _ (Or.inr (Or.inl rfl)), flF _ (Or.inr (Or.inr (Or.inl rfl)))⟩ d3
      (fun k' tier h1 h2 => agO k' tier (by omega) h2 (by omega)) _ (hlss _ _) ?_
    exact hset u _ _ _ hR.e hP' hS' (flF _ (Or.inr (Or.inr (Or.inr rfl)))) d3 (fun k' tier _ h2 h3 h4 => agO k' tier h2 h3 h4)
  · have n0 : ¬ inR (L.geo k 0) c := fun hc => h1 ⟨k, 0, hk19, by decide, hc⟩
    have n1 : ¬ inR (L.geo k 1) c := fun hc => h1 ⟨k, 1, hk19, by decide, hc⟩
    rw [fr3 c n0 n1]; exact hm c h2


end

theorem dWN_snd (d : UInt64) : (dWN d).2 = 0 := rfl

section
variable {σ : Type}

theorem eInternApp2_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (t : PanSemStateFiniteExact 64 σ) (L : Layout)
    (FLn FLl FLs FLe KB : BitVec 64) (st : EStore) (f a : EIdx)
    (hR : SRep t L FLn FLl FLs FLe st) (hS : SepK L FLn FLl FLs FLe KB 2 13)
    (hkbd : t.memaddrs KB ∧ t.memaddrs (KB + 8)) (hkb8 : KB ≠ KB + 8)
    (hb0 : L.base 13 0 = (0 : UInt32).toUInt64.toBitVec * 2147483648 + 1073741824)
    (hb1 : L.base 13 1 = (1 : UInt32).toUInt64.toBitVec * 2147483648 + 1073741824)
    (lkb : t.locals.lookup lKb = some (.val (.word KB)))
    (lef : t.locals.lookup lEf = some (.val (.word (Enc.idxW f))))
    (lea : t.locals.lookup lEa = some (.val (.word (Enc.idxW a))))
    (ldir : t.locals.lookup lDir = some (.val (.word L.DIR)))
    (lfle : t.locals.lookup lFle = some (.val (.word FLe)))
    (hw : ∀ y, y ∈ bin2Scratch → ∃ w, t.locals.lookup y = some (.val (.word w))) :
    (ERes t L FLn FLl FLs FLe KB 2 st (st.intern (.app f a))
      (evaluateHOLFiniteState t (eBin2With (.const 0) (eRestApp Der.appDataE 13 2)))) ∧
      (Stop (evaluateHOLFiniteState t (eBin2With (.const 0) (eRestApp Der.appDataE 13 2))).1 ∨
        ((st.view f).isSome = true ∧ (st.view a).isSome = true)) := by
  have hint := estore_app st f a
  simp only at hint
  have hd : st.derOfView (.app f a) = Der.appDataW (st.derived f) (st.derived a) := Der.derOfApp_eq ra st f a
  rw [hd] at hint
  have h2 : ∀ y : AppNode, (Enc.encApp y).length = 2 := fun y => rfl
  exact eBin2_gen t L FLn FLl FLs FLe KB st f a 13 (.const 0) (fun _ _ => 0)
    (fun s _ _ _ _ => eval_const s _) (eRestApp Der.appDataE 13 2) _
    (fun u hR' hK' hm hd' hc hg hta ldv ldv2 lsk lfle' ldir' lkb' hw5 ldf lda =>
      eRestApp_spec t u L FLn FLl FLs FLe KB 2 13 st Enc.encApp Enc.encApp_inj (mkW 0) (mkW 1) (2 ^ 30)
        (fun i hi => by rw [hb0]; exact idxW_mkW 0 (by decide) i hi)
        (fun i hi => by rw [hb1]; exact idxW_mkW 1 (by decide) i hi)
        (fun tier ht => Nat.le_trans (hS.cap tier ht) (by decide))
        st.pers.apps st.scr.apps _ ⟨f, a⟩ _ _
        (fun P' S' => { st with pers := { st.pers with apps := P' }, scr := { st.scr with apps := S' } })
        hint (fun _ _ => rfl) (fun v v' P' S' h1 h2 h3 h4 h5 h6 => erep_apps h1 P' S' h2 h3 h4 h5 h6)
        hS (by decide) (by decide) rfl (by decide) hR' hR'.e.p4 hR'.e.s4 h2 hK' hm hd' hc hg hta
        Der.appDataE _ _ (fun s h1 h2 => Der.appDataE.eval s _ _ h1 h2) ⟨_, ldv⟩ ldf lda
        (by rw [dWN_snd] at ldv2 ⊢; exact ldv2) lsk
        lfle' ldir' lkb' hw5)
    hR hS hkbd hkb8 lkb lef lea ldir lfle hw

end

end ConPanqueque.V
