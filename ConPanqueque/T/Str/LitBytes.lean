import ConPanqueque.T.Str.StrCtor
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.Hash

/-!
# Interning a byte array literal

`internLitBytes(p)`: `p` holds the block `[n, b₁, …, bₙ]` (one byte a word). Its length cell is overwritten by the
key's tag `2`, so the block is the key `2 :: bytesW b` in place; then the string literal's hash and table intern
run on it (`ByteArray.hash` is `leanStringHash` of the bytes, as `String.hash` is).
-/

namespace ConPanqueque.V

variable {σ : Type}

theorem eInternLitBytes_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (t : PanSemStateFiniteExact 64 σ)
    (L : Layout) (FLn FLl FLs FLe KB : BitVec 64) (st : EStore) (ba : ByteArray)
    (hR : SRep t L FLn FLl FLs FLe st) (hS : SepK L FLn FLl FLs FLe KB (Enc.encLit ⟨.byteArrayVal ba⟩).length 17)
    (hK : Words t KB (Enc.encLit ⟨.byteArrayVal ba⟩)) (hwl : (Enc.encLit ⟨.byteArrayVal ba⟩).length < 2 ^ 61)
    (hb0 : L.base 17 0 = (0 : UInt32).toUInt64.toBitVec * 2147483648 + ETag.lit.toUInt64.toBitVec * 67108864)
    (hb1 : L.base 17 1 = (1 : UInt32).toUInt64.toBitVec * 2147483648 + ETag.lit.toUInt64.toBitVec * 67108864)
    (lkb : t.locals.lookup lKb = some (.val (.word KB)))
    (len : t.locals.lookup lEn = some (.val (.word (BitVec.ofNat 64 (Enc.encLit ⟨.byteArrayVal ba⟩).length))))
    (lha : t.locals.lookup lHa = some (.val (.word (KB + 8))))
    (lhn : t.locals.lookup lHn = some (.val (.word (BitVec.ofNat 64 ba.data.toList.length))))
    (ldir : t.locals.lookup lDir = some (.val (.word L.DIR)))
    (lfle : t.locals.lookup lFle = some (.val (.word FLe)))
    (hw : ∀ y, y ∈ litStrScratch → ∃ w, t.locals.lookup y = some (.val (.word w))) :
    ERes t L FLn FLl FLs FLe KB (Enc.encLit ⟨.byteArrayVal ba⟩).length st (st.intern (.lit (.byteArrayVal ba)))
      (evaluateHOLFiniteState t (eLitStrWith (rRestE 17 (vv lEn) lFle))) := by
  have W : ∀ y, y ∈ litStrScratch → ∃ w, t.locals.lookup y = some (.val (.word w)) := hw
  let bs := ba.data.toList
  have hbl : (Enc.encLit ⟨.byteArrayVal ba⟩).length = bs.length + 1 := by simp [Enc.encLit, Enc.bytesW, bs]
  unfold eLitStrWith
  have H := strHash_spec t (KB + 8) bs (by omega) (words_tail (w := 2) hK) lha lhn (W lHh (by decide)) (W lHk (by decide))
  simp only at H
  rcases H with hs | ⟨hn, yp⟩
  · have ⟨res, hres⟩ : ∃ res, (evaluateHOLFiniteState t strHash).1 = some res := by
      rcases hs with h | ⟨ev, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    rw [seq_abort _ _ _ _ hres]; exact Or.inl hs
  generalize hy : evaluateHOLFiniteState t strHash = q at hn yp
  obtain ⟨qr, y⟩ := q
  simp only at hn yp; subst hn
  rw [seq_normal _ hy]
  obtain ⟨ym, yd, yc, yg, yt, yfr, yh⟩ := yp
  obtain ⟨wh, hwh⟩ := W lHv (by decide)
  have hh : leanStringHash bs = ConLeche.Literal.hash (.byteArrayVal ba) := by
    show _ = hash ba; rw [show hash ba = ByteArray.hash ba from rfl, ra.byteArrayHash]
  rw [seq_normal _ (ConsLoop.assign_local y lHv _ _ wh (eval_vv y lHh _ yh)
    (by rw [yfr _ (by decide) (by decide) (by decide) (by decide)]; exact hwh))]
  let y1 := setVarHOLFinite lHv (.val (.word (leanStringHash bs).toBitVec)) y
  have yb : ∀ z, z ≠ lHa → z ≠ lHn → z ≠ lHh → z ≠ lHk → z ≠ lHv → y1.locals.lookup z = t.locals.lookup z := by
    intro z a b c d e; lk [y1]; exact yfr z a b c d
  have nd : ∀ z ∈ bvarScratch, z ≠ lHa ∧ z ≠ lHn ∧ z ≠ lHh ∧ z ≠ lHk ∧ z ≠ lHv := by decide
  have m1 : y1.memory = t.memory := ym
  have hR1 : SRep y1 L FLn FLl FLs FLe st := srep_frame hR ⟨by rw [m1], by rw [m1], by rw [m1], by rw [m1]⟩ yd
    (fun _ _ _ _ => ⟨fun _ _ => by rw [m1], fun _ _ => by rw [m1]⟩)
  refine eres_back (eLitTail_spec ra y1 L FLn FLl FLs FLe KB st (.byteArrayVal ba) hR1 hS
    (fun j hj => by rw [m1]; exact ⟨yd ▸ (hK j hj).1, (hK j hj).2⟩) hwl hb0 hb1
    (by rw [yb _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lkb)
    (by rw [yb _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact len)
    (by rw [← hh]; exact lookup_setVar_same _ _ _)
    (by rw [yb _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ldir)
    (by rw [yb _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lfle)
    (fun z hz => by
      obtain ⟨a, b, c, d, e⟩ := nd z hz
      obtain ⟨w, hw⟩ := W z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      exact ⟨w, by rw [yb z a b c d e]; exact hw⟩) rfl) ym yd yc yg yt


end ConPanqueque.V

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

def lbP := ofString "lbp"
def fLitBytes := ofString "internLitBytes"
def lbLocals : List MlS := lEn :: lHn :: lHa :: litStrScratch

def lbTail : ProgHOL 64 :=
  .seq (.assign .local lKb (vv lbP)) (.seq (.assign .local lHa (.op .add [vv lbP, .const 8]))
    (eLitStrWith (rRestE 17 (vv lEn) lFle)))

/-- `internLitBytes(p)`. -/
def lbBody : ProgHOL 64 := prologue lbLocals
  (.seq (.assign .local lHn (.load .one (vv lbP)))
  (.seq (.assign .local lEn (.op .add [vv lHn, .const 1]))
  (.seq (.store (vv lbP) (.const 2)) lbTail)))

section
variable {σ : Type}

theorem lbTail_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (s : AState) (b : ByteArray) (o : Nat) (H0 : List (BitVec 64)) (hp0 : H0 <+: C.H) (ho0 : H0.length ≤ o)
    (hko : o + (Enc.encLit ⟨.byteArrayVal b⟩).length ≤ C.H.length) (hlen : (Enc.encLit ⟨.byteArrayVal b⟩).length < 2 ^ 60)
    (hkey : ∀ j (hj : j < (Enc.encLit ⟨.byteArrayVal b⟩).length), C.H[o + j]? = some ((Enc.encLit ⟨.byteArrayVal b⟩)[j]))
    {Γ : Env} {M : Mem} {D : List MlS} (hP : Γ.get lbP = some (cellA C o))
    (hEn : Γ.get lEn = some (BitVec.ofNat 64 (Enc.encLit ⟨.byteArrayVal b⟩).length))
    (hHn : Γ.get lHn = some (BitVec.ofNat 64 b.data.toList.length))
    (hdr : Γ.get lDir = some C.L.DIR) (hfl : Γ.get lFle = some C.FLe)
    (hDk : lKb ∈ D) (hDa : lHa ∈ D) (hDs : ∀ y, y ∈ litStrScratch → y ∈ D) :
    SpecR (Inv (σ := σ) C s Γ M D) lbTail s (internE (.lit (.byteArrayVal b))) (PostE (ctxH C H0)) := by
  unfold lbTail
  intro t ht
  have hHN : C.H.length ≤ C.HN := inv_heapLen ht
  have hlay := hok.heapLay
  obtain ⟨wk, hwk⟩ := ht.decl lKb hDk
  rw [seq_normal _ (ConsLoop.assign_local t lKb _ (cellA C o) wk (inv_ev ht (by simpa using hP)) hwk)]
  let t1 := setVarHOLFinite lKb (.val (.word (cellA C o))) t
  have lk0 : t.locals.lookup lbP = some (.val (.word (cellA C o))) := ht.env _ _ (by assumption)
  obtain ⟨wa, hwa⟩ := ht.decl lHa hDa
  rw [seq_normal _ (ConsLoop.assign_local t1 lHa _ (cellA C o + 8) wa
    (eval_add_c t1 lbP _ _ (by simp only [t1]; rw [lookup_setVar_other _ _ (by decide)]; exact lk0))
    (by simp only [t1]; rw [lookup_setVar_other _ _ (by decide)]; exact hwa))]
  let t2 := setVarHOLFinite lHa (.val (.word (cellA C o + 8))) t1
  have L2 : ∀ y, y ≠ lHa → y ≠ lKb → t2.locals.lookup y = t.locals.lookup y := fun y h1 h2 => by
    simp only [t2, t1]; rw [lookup_setVar_other _ _ h1, lookup_setVar_other _ _ h2]
  have hw : ∀ y, y ∈ litStrScratch → ∃ w, t2.locals.lookup y = some (.val (.word w)) := by
    intro y hy
    obtain ⟨w, hw⟩ := ht.decl y (hDs y hy)
    have hne : y ≠ lKb ∧ y ≠ lHa := by
      simp only [litStrScratch, bvarScratch, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact ⟨w, by rw [L2 y hne.2 hne.1]; exact hw⟩
  have hW : Words t2 (cellA C o) (Enc.encLit ⟨.byteArrayVal b⟩) := by
    intro k hk
    have hk' : o + k < C.H.length := by omega
    have := heap_cell ht.sr (o + k) hk'
    have e := hkey k hk
    rw [List.getElem?_eq_getElem hk'] at e
    simp only [Option.some.injEq] at e
    rw [cellA_off]
    exact ⟨this.1, by rw [← e]; exact this.2⟩
  have hS := sepK_heap hok o (Enc.encLit ⟨.byteArrayVal b⟩).length (by omega)
  rcases eInternLitBytes_spec ra t2 C.L C.FLn C.FLl C.FLs C.FLe (cellA C o) s.store b
      (sr_of_eq (u := t2) ht.sr rfl rfl rfl rfl).rep hS hW (by omega) hok.b0Lit hok.b1Lit
      (by simp only [t2]; rw [lookup_setVar_other _ _ (by decide)]; exact lookup_setVar_same _ _ _)
      (by rw [L2 _ (by decide) (by decide)]; exact ht.env _ _ (by assumption))
      (lookup_setVar_same _ _ _)
      (by rw [L2 _ (by decide) (by decide)]; exact ht.env _ _ (by assumption))
      (by rw [L2 _ (by decide) (by decide)]; exact ht.env _ _ (by assumption))
      (by rw [L2 _ (by decide) (by decide)]; exact ht.env _ _ (by assumption)) hw with
    hs' | ⟨hr, hsr, hc, hg, hd, _, hm⟩
  · exact Or.inl hs'
  have hrun := internNodeE_lit s (.byteArrayVal b)
      (Nat.le_trans (tabAt_size_le hsr.e.p8) (hok.sepLit.cap 0 (by decide)))
      (Nat.le_trans (tabAt_size_le hsr.e.s8) (hok.sepLit.cap 1 (by decide)))
  right
  have keyne : ∀ c, (∃ i, i < C.HN ∧ c = C.HB + BitVec.ofNat 64 (8 * i) ∧ (i < o ∨ o + (Enc.encLit ⟨.byteArrayVal b⟩).length ≤ i)) →
      ∀ j, j < (Enc.encLit ⟨.byteArrayVal b⟩).length → c ≠ cellA C o + BitVec.ofNat 64 (8 * j) := by
    rintro c ⟨i, hi, rfl, hio⟩ j hj
    rw [cellA_off]
    exact cellA_ne C i (o + j) hi (by omega) hlay (by omega)
  refine ⟨_, hr, (s.store.intern (.lit (.byteArrayVal b))).2, { s with store := (s.store.intern (.lit (.byteArrayVal b))).1 },
    ?_, rfl, ?_⟩
  · show internNodeE (.lit (.byteArrayVal b)) s = _
    exact hrun
  · exact ⟨hsr, by rw [hg]; exact ht.sr.gdir, by rw [hg]; exact ht.sr.gfln, by rw [hg]; exact ht.sr.gfll,
      by rw [hg]; exact ht.sr.gfls, by rw [hg]; exact ht.sr.gfle, by rw [hg]; exact ht.sr.gkb,
      by rw [hc]; exact ht.sr.code, fun j hj => by rw [hd]; exact ht.sr.kbuf j hj,
      fun mk => memoAtE_frame (ht.sr.memo mk)
        (fun c hc => hm c (hok.memoOut (.e mk) c hc) (fun j hj e => hok.heapMemo (.e mk) (o + j) (by omega)
          (by rw [cellA_off] at e; unfold cellA at e; rw [← e]; exact hc)))
        (fun k hk => hm _ (hok.mdescOut (.e mk) k hk) (fun j hj e => hok.mdescHeap (.e mk) (o + j) k (by omega) hk
          (by rw [cellA_off] at e; unfold cellA at e; exact e.symm))) hd,
      fun mk => memoAtNE_frame (ht.sr.memoN mk)
        (fun c hc => hm c (hok.memoOut (.n mk) c hc) (fun j hj e => hok.heapMemo (.n mk) (o + j) (by omega)
          (by rw [cellA_off] at e; unfold cellA at e; rw [← e]; exact hc)))
        (fun k hk => hm _ (hok.mdescOut (.n mk) k hk) (fun j hj e => hok.mdescHeap (.n mk) (o + j) k (by omega) hk
          (by rw [cellA_off] at e; unfold cellA at e; exact e.symm))) hd,
      fun ck => cacheAt_frame (ht.sr.cache ck)
        (fun c hc => hm c (hok.memoOut (.c ck) c hc) (fun j hj e => hok.heapMemo (.c ck) (o + j) (by omega)
          (by rw [cellA_off] at e; unfold cellA at e; rw [← e]; exact hc)))
        (fun k hk => hm _ (hok.mdescOut (.c ck) k hk) (fun j hj e => hok.mdescHeap (.c ck) (o + j) k (by omega) hk
          (by rw [cellA_off] at e; unfold cellA at e; exact e.symm))) hd,
      modeAt_frame ht.sr.mode
        (fun b ck c hc => hm c (hok.memoOut (.m b ck) c hc) (fun j hj e => hok.heapMemo (.m b ck) (o + j) (by omega)
          (by rw [cellA_off] at e; unfold cellA at e; rw [← e]; exact hc)))
        (fun b ck k hk => hm _ (hok.mdescOut (.m b ck) k hk) (fun j hj e => hok.mdescHeap (.m b ck) (o + j) k (by omega) hk
          (by rw [cellA_off] at e; unfold cellA at e; exact e.symm))) hd (by rw [hg]; rfl),
      envAt_frame ht.sr.env
        (fun b c hc => hm c (hok.memoOut (envR b) c hc) (fun j hj e => hok.heapMemo (envR b) (o + j) (by omega)
          (by rw [cellA_off] at e; unfold cellA at e; rw [← e]; exact hc)))
        (fun b k hk => hm _ (hok.mdescOut (envR b) k hk) (fun j hj e => hok.mdescHeap (envR b) (o + j) k (by omega) hk
          (by rw [cellA_off] at e; unfold cellA at e; exact e.symm)))
        (fun i hi => hm _ (hok.envOut i hi) (fun j hj e => hok.heapEnv (o + j) i (by omega) hi
          (by rw [cellA_off] at e; unfold cellA at e; exact e.symm))) hd ⟨by rw [hg]; rfl, by rw [hg]; rfl⟩, ht.sr.pins,
      heapEx_reframe (heapEx_prefix ht.sr.heap hp0)
        (fun i hi => by
          have hi' : i < H0.length := hi
          have := hp0.length_le
          exact hm _ (hok.heapOut i (by omega)) (keyne _ ⟨i, by omega, rfl, Or.inl (by omega)⟩)) hd (by rw [hg]; rfl),
      (internNodeE_wf ht.sr.twf viewOK_lit hrun).1, envDen_ext ht.sr.envd (internNodeE_wf ht.sr.twf viewOK_lit hrun).2,
      Ext.trans ht.sr.floor (internNodeE_wf ht.sr.twf viewOK_lit hrun).2,
      cachesOK_ext ht.sr.cok (internNodeE_wf ht.sr.twf viewOK_lit hrun).2 rfl⟩


theorem lb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lbLocals → (ctxEnv C ++ [lbP].zip vals).get x = none :=
  Knot.params_none C lbLocals [lbP] vals (by decide) (by decide)

theorem encLit_bytes_len (b : ByteArray) : (Enc.encLit ⟨.byteArrayVal b⟩).length = (Enc.bytesW b).length + 1 := rfl

/-- **`internLitBytes`**: the block at `o` is the caller's own (above `H0`); the answer's heap is `H0`. -/
theorem lb_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (s : AState) (b : ByteArray)
    (o : Nat) (H0 : List (BitVec 64)) (hp0 : H0 <+: C.H) (ho0 : H0.length ≤ o) (hb : BlkAt C.H o (Enc.bytesW b)) :
    SpecR (Pre (σ := σ) C s [(lbP, cellA C o)]) lbBody s (internE (.lit (.byteArrayVal b))) (PostE (ctxH C H0)) := by
  refine specR_prologue (postE_locals _) (lb_none C [cellA C o]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsm := blk_small0 hok ht0.sr hb
  have hbl := blkAt_len hb
  have hln : (Enc.bytesW b).length = b.data.toList.length := by simp [Enc.bytesW]
  refine UD.specR_heapLoadI' lHn (vv lbP) o _ hb.1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lEn _ (BitVec.ofNat 64 ((Enc.bytesW b).length + 1)) (by decide)
    (by simp [sev]; exact word_add1_eq _) ?_
  have ho : o < C.H.length := by omega
  refine specR_heapStoreI hok (vv lbP) (.const 2) o ho 2 (by simp +decide [Env.get, ctxEnv]) rfl ?_
  refine lbTail_spec ra (ctxH C (C.H.set o 2)) (ctxOK_H hok _) s b o H0 (prefix_set_ge hp0 _ ho0 _) ho0
    (by rw [encLit_bytes_len]; show _ ≤ (C.H.set o 2).length; simp; omega) (by rw [encLit_bytes_len]; omega) (fun j hj => ?_)
    (by simp +decide [Env.get, ctxEnv] <;> rfl) (by simp +decide [Env.get, encLit_bytes_len])
    (by simp +decide [Env.get, hln]) (by simp +decide [Env.get, ctxEnv] <;> rfl) (by simp +decide [Env.get, ctxEnv] <;> rfl)
    (by decide) (by decide) (by decide)
  show (C.H.set o 2)[o + j]? = _
  rcases j with _ | j
  · rw [Nat.add_zero, List.getElem?_set_self ho]; rfl
  · rw [List.getElem?_set_ne (by omega)]
    have := hb.2 j (by rw [encLit_bytes_len] at hj; omega)
    rw [show o + (j + 1) = o + 1 + j by omega, this]; rfl

end

end ConPanqueque.T.Str
