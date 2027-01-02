import ConPanqueque.Lift.Checker.EngLater

/-!
# other words for the nodes that do not exist yet

The translation of node ids says something about the nodes in use only.  **`EPre.renum`**: the invariant of the engine holds with a translation that has other words from `nn` on, and
with the slots of the memo of closed terms that belong to it.  The front end gives a new node its word when it makes it: nodes with free variables take words in between.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW pair pair_lo pair_inj MemoFlat Fld)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

/-- `I` with other words for the nodes. -/
def reN (I : IdMap) (N : Nat → W) : IdMap := { I with N := N }

/-! ### The class checks do not use the slots -/

section
variable {ops ops' : AtomOps} {io : InstOps} {cmp : LvlCmp}

theorem zcl2_ops (h1 : ops'.linst = ops.linst) (u i : Nat) : zcl2 ops' cmp u i = zcl2 ops cmp u i := by unfold zcl2; rw [h1]

theorem headTC2_ops (h1 : ops'.linst = ops.linst) (c ls n : Nat) : headTC2 ops' io cmp c ls n = headTC2 ops io cmp c ls n := by
  funext s; unfold headTC2; simp only [zcl2_ops h1]

theorem leafTC2_ops (h1 : ops'.linst = ops.linst) (h2 : ops'.lsinst = ops.lsinst) (i : Nat) (l : TLeaf2) : leafTC2 ops' io cmp i l = leafTC2 ops io cmp i l := by
  cases l <;> unfold leafTC2 <;> simp only [zcl2_ops h1, headTC2_ops h1, h2]

theorem typeNode2_ops (h1 : ops'.linst = ops.linst) (h2 : ops'.lsinst = ops.lsinst) (f : Nat → Nat → M (Option Bool)) (t i : Nat) :
    typeNode2 ops' io cmp f t i = typeNode2 ops io cmp f t i := by
  funext s; unfold typeNode2; simp only [leafTC2_ops h1 h2]

theorem constTC2_ops (h1 : ops'.linst = ops.linst) (h2 : ops'.lsinst = ops.lsinst) (c ls : Nat) : constTC2 ops' io cmp c ls = constTC2 ops io cmp c ls := by
  funext s; unfold constTC2; simp only [typeNode2_ops h1 h2]

theorem varTC2_ops (h1 : ops'.linst = ops.linst) (t n : Nat) : varTC2 ops' cmp t n = varTC2 ops cmp t n := by
  funext s; unfold varTC2; simp only [zcl2_ops h1]

theorem atc2_ops (h1 : ops'.linst = ops.linst) (h2 : ops'.lsinst = ops.lsinst) : ∀ k v n, atc2 ops' io cmp k v n = atc2 ops io cmp k v n
  | 0, _, _ => by unfold atc2; rfl
  | k + 1, v, n => by
    funext s; unfold atc2
    simp only [headTC2_ops h1, varTC2_ops h1, typeNode2_ops h1 h2, atc2_ops h1 h2 k]

theorem termNode2_ops (h1 : ops'.linst = ops.linst) (h2 : ops'.lsinst = ops.lsinst) (f : Nat → M (Option Bool)) (n e : Nat) :
    termNode2 ops' io cmp f n e = termNode2 ops io cmp f n e := by
  have hm : ∀ i l, mleafTC2 ops' io cmp i l = mleafTC2 ops io cmp i l := fun i l => by
    cases l <;> unfold mleafTC2 <;> simp only [constTC2_ops h1 h2, h2]
  funext s; unfold termNode2; simp only [hm]

theorem fast2_ops (h1 : ops'.linst = ops.linst) (h2 : ops'.lsinst = ops.lsinst) : ∀ k v, fast2 ops' io cmp k v = fast2 ops io cmp k v
  | 0, _ => by unfold fast2; rfl
  | k + 1, v => by
    funext s; unfold fast2
    have e : fast2 ops' io cmp k = fast2 ops io cmp k := funext fun v => fast2_ops h1 h2 k v
    simp only [constTC2_ops h1 h2, atc2_ops h1 h2, termNode2_ops h1 h2, e]
end

theorem lvlInst_slot (slot slot' : Nat → Nat → Nat) : lvlInst slot' = lvlInst slot := by
  have e : ∀ i ps a acc, lparGo (lvlOps slot') i ps a acc = lparGo (lvlOps slot) i ps a acc := fun i ps => by
    induction ps with
    | nil => intro a acc; unfold lparGo; rfl
    | cons p ps ih =>
      intro a acc; unfold lparGo
      rw [show (lvlOps slot').linst = (lvlOps slot).linst from rfl]; simp only [ih]
  unfold lvlInst; congr 1; funext a ps i; unfold lparOps; rw [e]

theorem VCls.slot {slot slot' : Nat → Nat → Nat} {cmp : LvlCmp} {fs : State} {v : Nat} {r : Option Bool} (h : VCls (lvlOps slot) (lvlInst slot) cmp fs v r) :
    VCls (lvlOps slot') (lvlInst slot') cmp fs v r := fun t a b k hk => by
  rw [lvlInst_slot slot slot', fast2_ops (ops := lvlOps slot) (ops' := lvlOps slot') rfl rfl]; exact h t a b k hk

theorem CCls.slot {slot slot' : Nat → Nat → Nat} {cmp : LvlCmp} {fs : State} {c : Nat} {r : Option Bool} (h : CCls (lvlOps slot) (lvlInst slot) cmp fs c r) :
    CCls (lvlOps slot') (lvlInst slot') cmp fs c r := fun t a b ls h1 h2 => by
  rw [lvlInst_slot slot slot', constTC2_ops (ops := lvlOps slot) (ops' := lvlOps slot') rfl rfl]; exact h t a b ls h1 h2

/-! ### The machine -/

section
variable {C : Ctx} {A : W → Prop} {m : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array NM.L2.FCell} {nn nf nv : Nat} {fs : State} {ty : Gh} {N : Nat → W}

theorem toKey_reN (hN : ∀ n, n < nn → N n = I.N n) {r : VRec} (h : Rng nv nf nn r) : toKey (reN I N) r = toKey I r := by
  cases r <;> simp only [Rng, toKey, reN] at h ⊢ <;> rw [hN _ h.1]

theorem IdOK.renum (h : IdOK I nv nf nn) (hN : ∀ n, n < nn → N n = I.N n) : IdOK (reN I N) nv nf nn :=
  { h with
    N_lt := fun n hn => by show (N n).toNat < _; rw [hN n hn]; exact h.N_lt n hn
    N_inj := fun n n' a b e => h.N_inj n n' a b (by rw [← hN n a, ← hN n' b]; exact e) }

theorem VFlat.renum {vals : Array VRec} (h : VFlat I S nf nn vals) (hN : ∀ n, n < nn → N n = I.N n) : VFlat (reN I N) S nf nn vals :=
  { h with
    ids := IdOK.renum h.ids hN
    row := fun v r h0 hv => (h.row v r h0 hv).trans (toKey_reN hN (h.rng v r h0 hv)).symm
    tys := fun n f h0 => by
      obtain ⟨a, b, c⟩ := h.tys n f h0
      exact ⟨a, b, by show _ = VKey.row 10 (N n) (I.F f) 0; rw [hN n b.1]; exact c⟩ }

theorem MemoFlat.renum {ev : List ((Nat × Nat) × Nat)} {t : Nat → Nat → W} (h : MemoFlat C A I nf nn m ev t) (hN : ∀ n, n < nn → N n = I.N n) :
    MemoFlat C A (reN I N) nf nn m ev t := by
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g, h1, fun o k ho hk => ?_, fun f hf => ?_⟩
  · obtain ⟨f, n, a, b, e⟩ := h2 o k ho hk
    exact ⟨f, n, a, b, by show k = pair (I.F f) (N n); rw [hN n b]; exact e⟩
  · obtain ⟨mn, me, mt, c⟩ := h3 f hf
    exact ⟨mn, me, mt, {
      r1 := c.r1
      r2 := c.r2
      r3 := c.r3
      emp := fun e => ⟨(c.emp e).1, (c.emp e).2.1, fun o n hn ho => by show g o (pair (I.F f) (N n)) = 0; rw [hN n hn]; exact (c.emp e).2.2 o n hn ho⟩
      hev := fun n hn => by show Memo.look g mn me 8 (pair (I.F f) (N n)) = _; rw [hN n hn]; exact c.hev n hn
      hty := fun n hn => by show Memo.look g mn mt 12 (pair (I.F f) (N n)) = _; rw [hN n hn]; exact c.hty n hn
      own := c.own.imp id fun ⟨n, a, b⟩ => ⟨n, a, by show mn = N n; rw [hN n a]; exact b⟩ }⟩

theorem Mach.renum (h : Mach C m I S F cells nn fs ty) (hs : fs.nodes.size = nn) (hc : fs.COK) (hN : ∀ n, n < nn → N n = I.N n) : Mach C m (reN I N) S F cells nn fs ty :=
  { h with
    st := { h.st with
      vf := VFlat.renum h.st.vf hN
      ff := { h.st.ff with row := h.st.ff.row } }
    memo := MemoFlat.renum h.memo hN
    n0 := fun n hn => by show N n ≠ 0; rw [hN n hn]; exact h.n0 n hn
    org := ⟨fun v h0 hv => (h.org.rd v h0 hv).trans (by
      cases e : NM.assoc v fs.c.org with
      | none => rfl
      | some p =>
        show pair _ _ = pair _ (N p.2)
        rw [hN _ (by rw [← hs]; exact (hc.org _ (assoc_in e)).2.1)]; rfl), h.org.lt⟩
    col := ⟨h.col.rd, h.col.zero, h.col.lrd⟩
    pool := h.pool
    dep := by
      obtain ⟨dv, df, a, b⟩ := h.dep
      exact ⟨dv, df, ⟨a.z, a.vw, a.fw, a.le, a.row, a.fr, a.tw⟩, b⟩ }

theorem NodeRep.renum {nodes : Array NEnt} (h : NodeRep C m I nn nodes) (hN : ∀ n, n < nn → N n = I.N n) : NodeRep C m (reN I N) nn nodes := by
  have hl : ∀ {n e}, nodes[n]? = some e → n < nn := fun q => h.sz ▸ (Array.getElem?_eq_some_iff.mp q).1
  refine ⟨h.sz, h.cap, fun n hn => by show _ ≤ (N n).toNat; rw [hN n hn]; exact h.lo n hn, fun n hn => by show (N n).toNat % 16 = 0; rw [hN n hn]; exact h.al n hn, fun n e hn => ?_, fun n e hn => ?_, fun n e hn ho => ?_, fun n hn => by
    show ∃ w, ld32 C m (N n + 12) = _ ∧ _
    rw [hN n hn]; exact h.rng n hn⟩
  · show NodeRow C m _ nn (N n) e
    rw [hN n (hl hn)]
    obtain ⟨r, a, b⟩ := h.row n e hn
    refine ⟨?_, a, b⟩
    cases q : e.row <;> rw [q] at r <;> simp only [NRow, reN] at r ⊢
    case app f x hd => obtain ⟨a1, a2, a3, a4, b1, b2, b3⟩ := r; rw [hN _ b1, hN _ b2, hN _ b3]; exact ⟨a1, a2, a3, a4, b1, b2, b3⟩
    case lam t b => obtain ⟨a1, a2, a3, b1, b2⟩ := r; rw [hN _ b1, hN _ b2]; exact ⟨a1, a2, a3, b1, b2⟩
    case pi t b => obtain ⟨a1, a2, a3, b1, b2⟩ := r; rw [hN _ b1, hN _ b2]; exact ⟨a1, a2, a3, b1, b2⟩
    case letE t v b => obtain ⟨a1, a2, a3, a4, b1, b2, b3⟩ := r; rw [hN _ b1, hN _ b2, hN _ b3]; exact ⟨a1, a2, a3, a4, b1, b2, b3⟩
    case proj s i x => obtain ⟨a1, a2, a3, a4, b1, b2, b3⟩ := r; rw [hN _ b3]; exact ⟨a1, a2, a3, a4, b1, b2, b3⟩
    all_goals exact r
  · show ∃ w, ld32 C m (N n >>> (2 : Nat) + 536870912) = _ ∧ _
    rw [hN n (hl hn)]; exact h.ovf n e hn
  · show ∃ w, ld32 C m (N n >>> (2 : Nat) + 536870912) = _ ∧ _
    rw [hN n (hl hn)]; exact h.far n e hn ho

theorem LcOK.renum (h : LcOK C m I nn fs) (hN : ∀ n, n < nn → N n = I.N n) : LcOK C m (reN I N) nn fs := fun j hj =>
  ⟨(h j hj).1, fun i n v ha => by
    obtain ⟨a, b, c, d, e⟩ := (h j hj).2 i n v ha
    exact ⟨a, b, c, by show _ = lcK i (N n); rw [hN n b]; exact d, e⟩⟩
end

/-! ### The tables -/

section
variable {C : Ctx} {ch : W} {g : Gh} {m : W → W} {I : IdMap} {fs : State} {N : Nat → W} {nn : Nat}

theorem KNode.lt {n : Nat} (h : KNode fs n) : n < fs.nodes.size := by
  obtain ⟨e, h, -⟩ := h; exact (Array.getElem?_eq_some_iff.mp h).1

theorem TyRep.renum (h : TyRep C ch g m I fs) (hN : ∀ n, n < fs.nodes.size → N n = I.N n) : TyRep C ch g m (reN I N) fs :=
  have hk : ∀ {n f}, KNode fs n → tyKey (reN I N) n f = tyKey I n f := fun {n f} q => by show pair _ (N n) = pair _ _; rw [hN n q.lt]; rfl
  { h with
    tyi := by
      obtain ⟨F, f1, f2, f3⟩ := h.tyi
      exact ⟨F, f1, fun k q => have ⟨n, f, t, a, b, c⟩ := f2 k q; ⟨n, f, t, a, b, c.trans (hk a).symm⟩, fun n f t a b => by rw [hk a]; exact f3 n f t a b⟩
    gua := h.gua }

theorem FyRep.renum (h : FyRep C g m I fs []) (hN : ∀ n, n < fs.nodes.size → N n = I.N n) : FyRep C g m (reN I N) fs [] :=
  have hk : ∀ {q}, q ∈ [] ++ fs.c.t.tyf → fkW (reN I N) q.1 = fkW I q.1 := fun {q} hq => by
    obtain ⟨k, x⟩ := q
    have hf := (h.kok _ hq).key
    cases k with
    | val v => rfl
    | node n f => show pair _ (N n) = pair _ _; rw [hN n hf.1]; rfl
  { h with
    kok := fun q hq => by
      have e := h.kok q hq
      refine ⟨e.key, ?_, ?_⟩
      · have a := e.ty; cases b : q.2.1 <;> rw [b] at a <;> exact a
      · have a := e.pend; cases b : q.2.2 <;> rw [b] at a <;> exact a
    plain := h.plain
    clos := h.clos
    node := h.node
    org := by
      obtain ⟨t, cr, cq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.org
      refine ⟨t, cr, cq, h1, h2, h3, h4, h5, h6, fun k q => ?_, fun key p a => ?_⟩
      · obtain ⟨key, p, a, b⟩ := h7 k q
        exact ⟨key, p, a, b.trans (hk (NM.assoc_mem a)).symm⟩
      · rw [hk (NM.assoc_mem a)]
        have q := h8 key p a
        cases b : p.2 <;> rw [b] at q <;> exact q
    nhi := fun n hn => by show (N n).toNat < _; rw [hN n hn]; exact h.nhi n hn }

theorem CtW.renum {S : SPar} {a : Atoms} {p : Nat} {rl w : W} {e : NM.L2.CEnt} (h : CtW C S m I nn a p rl w e) (hN : ∀ n, n < nn → N n = I.N n) : CtW C S m (reN I N) nn a p rl w e :=
  { h with
    val := fun k => ⟨by show _ = some (N e.val); rw [hN _ (h.val k).2]; exact (h.val k).1, (h.val k).2⟩
    ctor := fun k => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.ctor k
      exact ⟨a1, a2, a3, a4, by show _ = some (N e.ty); rw [hN _ a6]; exact a5, a6⟩
    ind := fun k => by
      obtain ⟨a1, a2, a3, a5, a6, a7⟩ := h.ind k
      exact ⟨a1, a2, a3, by show _ = some (N e.ty); rw [hN _ a6]; exact a5, a6, a7⟩
    gen := fun k => by
      obtain ⟨a2, a3, a5, a6⟩ := h.gen k
      exact ⟨a2, a3, by show _ = some (N e.ty); rw [hN _ a6]; exact a5, a6⟩
    bod := fun k => by
      obtain ⟨off, a1, a2, a3, a4⟩ := h.bod k
      exact ⟨off, a1, a2, a3, fun i bn hb => have ⟨b1, b3⟩ := a4 i bn hb; ⟨by show _ = some (N bn); rw [hN _ b3]; exact b1, b3⟩⟩
    recu := fun k => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.recu k
      refine ⟨a1, a2, a3, a4, a5, a6, a7, fun j re hj => ⟨?_, (a8 j re hj).2⟩⟩
      have q := (a8 j re hj).1
      exact { q with
        body := by show _ = some (N re.body); rw [hN _ q.bodyLt]; exact q.body
        pins := fun z => by
          obtain ⟨off, b1, b2, b3, b4⟩ := q.pins z
          exact ⟨off, b1, b2, b3, fun i pn hp => ⟨by show _ = some (N pn); rw [hN _ (b4 i pn hp).2]; exact (b4 i pn hp).1, (b4 i pn hp).2⟩⟩ } }

theorem CtTab.renum {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {a : Atoms} {ct : CTab} (h : CtTab C S Lp Rl nn m I a ct) (hN : ∀ n, n < nn → N n = I.N n) :
    CtTab C S Lp Rl nn m (reN I N) a ct := fun c hc => have ⟨w, w1, q⟩ := h c hc; ⟨w, w1, q.renum hN⟩

theorem prRep_renum (h : PrRep C m I fs) : PrRep C m (reN I N) fs := by
  have e : ∀ l k, wordsOf (reN I N) l k = wordsOf I l k := fun l k => by
    induction l with
    | nil => rfl
    | cons p l ih => unfold wordsOf; rw [ih]; rfl
  refine ⟨h.ok, ?_⟩
  simp only [e]; exact h.map

/-- **All the tables.** -/
theorem tb_renum {hD : DomL C} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {slot slot' : Nat → Nat → Nat} {cmp : LvlCmp} {φ : HolFfiState σ}
    (h : (tb (σ := σ) C hD S Lp Rl fs.nodes.size slot cmp ch []).J g m φ I fs) (hw : fs.WF) (hN : ∀ n, n < fs.nodes.size → N n = I.N n) :
    (tb (σ := σ) C hD S Lp Rl fs.nodes.size slot' cmp ch []).J g m φ (reN I N) fs := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hma⟩, hpf⟩, hpr⟩, hfy⟩, hch⟩, hsub⟩, hleq⟩, hct⟩, hcfg⟩, hmore⟩, hcls⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty.renum hN, .of (hma.now.keepN (fun _ _ => rfl) (fun _ _ => rfl) hN (.refl _) hw fun _ _ => rfl) hw⟩, hpf⟩, prRep_renum hpr⟩, hfy.renum hN⟩, ⟨hch.kok, hch.map⟩⟩, hsub⟩, hleq⟩, hct.renum hN⟩, hcfg⟩, hmore⟩,
    ⟨hcls.vz, fun v h0 hv => (hcls.v v h0 hv).imp id fun ⟨r, a, b⟩ => ⟨r, a, b.slot⟩,
      fun c hc hk => have ⟨w, y, a1, a2, a3, a4, a5⟩ := hcls.c c hc hk; ⟨w, y, a1, a2, a3, a4, a5.imp id fun ⟨r, a, b⟩ => ⟨r, a, b.slot⟩⟩, hcls.ci, hcls.ar⟩⟩
end

/-! ### The engine -/

section
variable {C : Ctx} {ops ops' : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {L' : LvlSvc σ C ops' X} {I : IdMap} {fs : State} {N : Nat → W} {ty : Gh} {b : W} {s : St σ}

/-- **Other words for the nodes to come.** -/
theorem EPre.renum {T : RestSvc σ L.A} {T' : RestSvc σ L'.A} (h : EPre L T fs.nodes.size ty b s I fs) (hN : ∀ n, n < fs.nodes.size → N n = I.N n)
    (hL : L'.Rep s.mem fs.atoms) (hE : EvC L' (reN I N) fs.nodes.size) (hJ : T'.J ty s.mem s.ffi (reN I N) fs) : EPre L' T' fs.nodes.size ty b s (reN I N) fs := by
  obtain ⟨⟨cells, hP, hFt⟩, hC, -⟩ := h
  obtain ⟨S, F, hMa⟩ := hP.evm.mach
  refine ⟨⟨cells, ⟨{
    mach := ⟨S, F, hMa.renum rfl hP.cok hN⟩
    far := ⟨hP.evm.far.sz, fun c x a d => have q := hP.evm.far.row c x a d; ⟨q.v, q.next, q.jump, q.len, q.vd, q.lt⟩⟩
    frc := fun j hj k a d => ⟨(hP.evm.frc j hj k a d).ok⟩
    nod := hP.evm.nod.renum hN
    lc := hP.evm.lc.renum hN
    kv := hP.evm.kv
    lvl := hL
    ss := hP.evm.ss
    hint := hP.evm.hint }, hE, hP.top, hP.wf, hP.cok⟩, ⟨hFt.cnt, hFt.tab⟩⟩, ?_, hJ⟩
  exact ⟨hC.zero, hC.wcc, hC.w, hC.red, hC.unf, hC.rwcc, hC.rw, hC.rred, hC.runf, hC.fixC, hC.fixW, hC.dom, hC.rdom, hC.ldom, hC.rlam⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.renum
