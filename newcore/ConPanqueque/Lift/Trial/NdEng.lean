import ConPanqueque.Lift.Trial.Renum
import ConPanqueque.Lift.Trial.RecInv
import ConPanqueque.Lift.Trial.NdFront

/-!
# Trial: a new node, for the engine

**`NodesOK.push`**: the node store of the model with one more node.  **`EPre.grow`**: the invariant of the engine when `nd_mk` has written the words of a node, for a store that
has the new node too, or for the same store when the node has free variables.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN absNRow NodesOK CtOK kindOf Bnd typeLeaf2 nodeRow)

variable {σ : Type}

/-! ### The store of the model -/

theorem push_get {α : Type} {ns : Array α} {e e' : α} {n : Nat} (h : (ns.push e)[n]? = some e') : ns[n]? = some e' ∨ (n = ns.size ∧ e' = e) := by
  rw [Array.getElem?_push] at h
  split at h
  · rename_i q; exact .inr ⟨q, (Option.some.inj h).symm⟩
  · exact .inl h

theorem push_old {α : Type} {ns : Array α} {e e' : α} {n : Nat} (h : ns[n]? = some e') : (ns.push e)[n]? = some e' := by
  have := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt this)]; exact h

/-- **One more node.** -/
theorem nodesOK_push {a : Atoms} {ns : Array NEnt} (h : NodesOK a ns) {e : NEnt} (hk : ∀ m ∈ e.row.kids, m < ns.size) (ha : e.row.AtomsOK a)
    (hm : e.mask = NM.nmask (absNRow a (absN a ns) e.row)) (hfr : e.far = NM.nfar (absNRow a (absN a ns) e.row)) (hl : e.lp = (absNRow a (absN a ns) e.row).hasLevelParam)
    (hh : ∀ f x hd, e.row = .app f x hd → hd < ns.size ∧ absN a ns hd = (absN a ns f).getAppFn) (hn : ∀ (n : Nat) (e' : NEnt), ns[n]? = some e' → e'.row ≠ e.row) :
    NodesOK a (ns.push e) ∧ (∀ n, n < ns.size → absN a (ns.push e) n = absN a ns n) ∧ absN a (ns.push e) ns.size = absNRow a (absN a ns) e.row := by
  have old : ∀ n, n < ns.size → absN a (ns.push e) n = absN a ns n := fun n hn =>
    NM.L2.absN_ext h (.refl a) (fun _ _ => push_old) n _ (Array.getElem?_eq_getElem hn)
  have new : absN a (ns.push e) ns.size = absNRow a (absN a ns) e.row := by
    rw [NM.L2.absN_eq (e := e) hk (by rw [Array.getElem?_push, ite_eq_left rfl])]
    exact NM.L2.absNRow_congr fun m q => old m (hk m q)
  have lt : ∀ {n e}, ns[n]? = some e → n < ns.size := fun q => (Array.getElem?_eq_some_iff.mp q).1
  refine ⟨⟨fun n e' q => ?_, fun n e' q => ?_, fun n e' q => ?_, fun n e' q => ?_, fun n e' q => ?_, fun n e' f x hd q r => ?_, fun n m e1 e2 q1 q2 r => ?_⟩, old, new⟩
  · rcases push_get q with q | ⟨rfl, rfl⟩
    · exact h.kids n e' q
    · exact hk
  · rcases push_get q with q | ⟨rfl, rfl⟩
    · exact h.atoms n e' q
    · exact ha
  · rcases push_get q with q | ⟨rfl, rfl⟩
    · rw [old n (lt q)]; exact h.mask n e' q
    · rw [new]; exact hm
  · rcases push_get q with q | ⟨rfl, rfl⟩
    · rw [old n (lt q)]; exact h.far n e' q
    · rw [new]; exact hfr
  · rcases push_get q with q | ⟨rfl, rfl⟩
    · rw [old n (lt q)]; exact h.lp n e' q
    · rw [new]; exact hl
  · rcases push_get q with q | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2⟩ := h.head n e' f x hd q r
      have hf := h.kids n e' q f (by rw [r]; simp [NRec.kids])
      have := lt q
      rw [old hd (by omega), old f (by omega)]; exact ⟨a1, a2⟩
    · obtain ⟨a1, a2⟩ := hh f x hd r
      rw [old hd a1, old f (hk f (by rw [r]; simp [NRec.kids]))]; exact ⟨a1, a2⟩
  · rcases push_get q1 with u1 | ⟨u1, v1⟩ <;> rcases push_get q2 with u2 | ⟨u2, v2⟩
    · exact h.nodup n m e1 e2 u1 u2 r
    · exact absurd (r.trans (congrArg NEnt.row v2)) (hn n e1 u1)
    · exact absurd (r.symm.trans (congrArg NEnt.row v1)) (hn m e2 u2)
    · exact u1.trans u2.symm

/-- The state with other nodes. -/
def withNs (fs : State) (ns : Array NEnt) : State := { fs with nodes := ns }

theorem withNs_le {fs : State} {ns : Array NEnt} (h : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ns[n]? = some e) : fs.Le (withNs fs ns) :=
  ⟨.refl _, h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem withNs_wf {fs : State} {ns : Array NEnt} (h : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ns[n]? = some e) (hw : fs.WF) (hn : NodesOK fs.atoms ns) : (withNs fs ns).WF :=
  ⟨hw.atoms, hn, hw.v0, fun id r q => (hw.rows id r q).mono (withNs_le h), hw.frames, hw.vnodup, hw.fnodup, hw.fcanon⟩

/-! ### The words that a new node may change -/

def NW (q : W) : Prop := q.toNat = 68719476744 ∨ q.toNat = 68719476840 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨
  q.toNat = 68719478152 ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (68719482944 ≤ q.toNat ∧ q.toNat < 68719483456) ∨ (8589934592 ≤ q.toNat ∧ q.toNat < 17179869184) ∨
  (34359738368 ≤ q.toNat ∧ q.toNat < 68719476736) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) ∨ (119185342464 ≤ q.toNat ∧ q.toNat < 119722213384) ∨ (123480309760 ≤ q.toNat ∧ q.toNat < 125896228864) ∨
  (136365211648 ≤ q.toNat ∧ q.toNat < 137438953472) ∨ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) ∨
  (181196029952 ≤ q.toNat ∧ q.toNat < 181732900864)

theorem nw_eng {q : W} (h : EngA q) : ¬ NW q := fun c => by
  have e1 : GSS.toNat = 68719477760 := rfl
  have e2 : GEP.toNat = 68719477936 := rfl
  have e4 : GFC.toNat = 68719477792 := rfl
  have e5 : nFAR.d.toNat = 68719481856 := rfl
  have e6 : nFAR.p.toNat = 220924477440 := rfl
  unfold NW at c
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · have := h.cases; omega
  · unfold AreaC at h; omega
  · unfold AreaL at h; omega
  · unfold AreaK at h; omega
  · rcases h with h | h | h
    · unfold AreaFC at h; omega
    · rw [h] at c; omega
    · unfold T64.Own at h; omega
  · have := h.num; omega
  · have := h.num; omega
  · have := h.num; omega
  · have := h.num; omega
  · have := h.num; omega
  · rw [h] at c; omega
  · have := AreaMa.num h; omega

/-! ### The bound of the bignums -/

open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob in
/-- **The numbers with a higher bound.** -/
theorem litRep_up {C : Ctx} (hC : Region.Dom C) {keep : Nat} {m m' : W → W} {a : Atoms} (h : LitRep C keep m a) (hk : Nd.Kp a (m 68719478152) (m' 68719478152))
    (e : ∀ q, LtA q → q ≠ 68719478152 → m' q = m q) : ∃ K, keep ≤ K ∧ m' 68719478152 = BitVec.ofNat 64 K ∧ LitRep C K m' a := by
  obtain ⟨N, off, L, nb, P, F, B, t, h1, h2, h3⟩ := h
  have hr := h1.rep
  have n1 := hr.n1; have kn := hr.kn
  obtain ⟨K, k1, k2, k3⟩ : ∃ K, keep ≤ K ∧ K ≤ N ∧ m' 68719478152 = BitVec.ofNat 64 K := by
    obtain ⟨u, v | ⟨x, x1, x2, x3⟩⟩ := hk
    · exact ⟨keep, Nat.le_refl _, kn, v.trans hr.kp⟩
    · have := (h3.big x).mp x2
      rw [x3, Nd.nw1_nat x1, hr.kp, BitVec.toNat_ofNat] at u
      refine ⟨x + 1, by omega, by omega, x3.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [Nd.nw1_nat x1, BitVec.toNat_ofNat]; omega
  have eb : ∀ q, BigOwn q → q.toNat ≠ 68719478152 → m' q = m q := fun q hq hn => e q (.inl hq) fun c => hn (by rw [c]; rfl)
  refine ⟨K, k1, k3, N, off, L, nb, P, F, B, t, ⟨?_, fun i i1 i2 k x hx => ?_, h1.sz, h1.dis⟩, h2.frame hC fun q hq => e q (.inr (.inr (.inl hq))) ?_, h3⟩
  · obtain ⟨ib, b, nb, bits, slots, hR, z1, z2, z3⟩ := hr.tab
    exact { hr with
      bgn := (eb _ (.inl (.inl (by decide))) (by decide)).trans hr.bgn
      lp := (eb _ (.inl (.inr (.inl (by decide)))) (by decide)).trans hr.lp
      kp := k3
      kn := k2
      r0 := fun i a b => by
        have := rowB_toNat (i := i) (by omega)
        exact (eb _ (.inr (.inr (by omega))) (by omega)).trans (hr.r0 i a b)
      r1 := fun i a b => by
        have := rowB_8 (i := i) (by omega)
        exact (eb _ (.inr (.inr (by omega))) (by omega)).trans (hr.r1 i a b)
      tab := ⟨ib, b, nb, bits, slots, hR.frame (layB hC) fun a ha => eb a (.inl (.inr (.inr (.inl ha)))) (by
        have e1 : aB.toNat = 68719482048 := rfl
        have e2 : pB.toNat = 172335562752 := rfl
        unfold T8.Own at ha; omega), z1, z2, z3⟩ }
  · obtain ⟨y1, y2⟩ := h1.el i i1 i2 k x hx
    have := (List.getElem?_eq_some_iff.mp hx).1
    have := hr.bnd i1 i2; have := hr.pool
    have ea := BLA_toNat (o := off i + k) (by omega)
    have := align8_toNat (BLA (off i + k))
    exact ⟨(ld32_congr (by omega) (eb _ (.inl (.inr (.inr (.inr (by omega))))) (by omega))).trans y1, y2⟩
  · rintro rfl
    have := LtA.num (.inr (.inr (.inl hq)))
    have e1 : aL.toNat = 68719483008 := rfl
    have e2 : pL.toNat = 176901062656 := rfl
    have e3 : (68719478152 : W).toNat = 68719478152 := rfl
    unfold BlOwn T8.Own at hq; omega

/-! ### The engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {S : SPar} {slot : Nat → Nat → Nat}
  {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State} {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp} {A : Atoms} {env : Env} {N : Nat → W} {ns : Array NEnt}

theorem ctW_more {m : W → W} {nn nn' : Nat} {a : Atoms} {p : Nat} {rl w : W} {e : NM.L2.CEnt} (h : CtW C S m I nn a p rl w e) (hn : nn ≤ nn') : CtW C S m I nn' a p rl w e :=
  have lt : ∀ {x}, x < nn → x < nn' := fun q => Nat.lt_of_lt_of_le q hn
  { h with
    val := fun k => ⟨(h.val k).1, lt (h.val k).2⟩
    ctor := fun k => have ⟨a1, a2, a3, a4, a5, a6⟩ := h.ctor k; ⟨a1, a2, a3, a4, a5, lt a6⟩
    ind := fun k => have ⟨a1, a2, a3, a5, a6, a7⟩ := h.ind k; ⟨a1, a2, a3, a5, lt a6, a7⟩
    gen := fun k => have ⟨a2, a3, a5, a6⟩ := h.gen k; ⟨a2, a3, a5, lt a6⟩
    bod := fun k => have ⟨off, a1, a2, a3, a4⟩ := h.bod k; ⟨off, a1, a2, a3, fun i bn hb => have ⟨b1, b3⟩ := a4 i bn hb; ⟨b1, lt b3⟩⟩
    recu := fun k => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.recu k
      refine ⟨a1, a2, a3, a4, a5, a6, a7, fun j re hj => ⟨?_, (a8 j re hj).2⟩⟩
      have q := (a8 j re hj).1
      exact { q with
        bodyLt := lt q.bodyLt
        pins := fun z => by
          obtain ⟨off, b1, b2, b3, b4⟩ := q.pins z
          exact ⟨off, b1, b2, b3, fun i pn hp => ⟨(b4 i pn hp).1, lt (b4 i pn hp).2⟩⟩ } }

/-- The slots of the memo of closed terms. -/
def slotOf (N : Nat → W) (i n : Nat) : Nat := lcJ (lcK i (N n))

/-- **The engine and a new node.** -/
theorem EPre.grow (hA : DomAll C) {l : List (Nat × Nat)} {c : Lsp}
    (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl fs.nodes.size cmp l c) fs.nodes.size ty b s I fs)
    (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, ¬ NW q → s'.mem q = s.mem q) (hL : LitI s.mem A env) (hL' : LitI s'.mem A env)
    {K : Nat} (hLR : LitRep C K s'.mem fs.atoms) (hns : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ns[n]? = some e) (hwf : NodesOK fs.atoms ns) (hhd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → HdOK fs c)
    (hN : ∀ n, n < fs.nodes.size → N n = I.N n) (hNr : NodeRep C s'.mem (reN I N) ns.size ns) (hN1 : ∀ n, n < ns.size → (N n).toNat < 2 ^ 31 + 2 ^ 27)
    (hN2 : ∀ n n', n < ns.size → n' < ns.size → N n = N n' → n = n') :
    EPre (lvlSvc hctx hA.domL hX (slotOf N) { S with fe := s'.mem, keep := K }) (recSvc hctx hA hX (slotOf N) { S with fe := s'.mem, keep := K } Lp Rl ns.size cmp l c) ns.size (ty.cut fs.nodes.size) b s'
      (reN I N) (withNs fs ns) := by
  have hle : fs.nodes.size ≤ ns.size := by
    refine Nat.le_of_not_lt fun q => ?_
    have q1 := hns ns.size _ (Array.getElem?_eq_getElem q)
    exact absurd (Array.getElem?_eq_some_iff.mp q1).1 (Nat.lt_irrefl _)
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨⟨hJ, hsip⟩, hlsp⟩ := h.tab
  have hJ1 := tb_renum (slot' := slotOf N) hJ hp.wf hN
  have hev := hp.evc
  have h1 : EPre (lvlSvc hctx hA.domL hX (slotOf N) S) (tb C hA.domL S Lp Rl fs.nodes.size (slotOf N) cmp 0 []) fs.nodes.size ty b s (reN I N) fs :=
    h.renum hN hp.evm.lvl ⟨hev.hX, hev.dom, fun _ _ _ _ => rfl⟩ hJ1
  have eng : ∀ q, EngA q → s'.mem q = s.mem q := fun q hq => hm q (nw_eng hq)
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => hm q fun x => by unfold NW at x; unfold AreaCt at hq; omega
  have fr : ∀ q, LvA q → s'.mem q = s.mem q := fun q hq => hm q fun x => by unfold NW at x; have := hq.num; omega
  have more : More fs (withNs fs ns) := ⟨rfl, rfl, rfl, .refl _, hns, fun _ _ => rfl, id⟩
  have hwf' : (withNs fs ns).WF := withNs_wf hns hp.wf hwf
  have hG : Gro fs (withNs fs ns) := ⟨rfl, rfl, rfl, hns, fun _ _ => rfl⟩
  have hk : Clsd fs := .of hp.wf.nodes
  have hS := hp.evm.lvl
  have hR : RepsN C { S with fe := s'.mem, keep := K } s'.mem fs.atoms :=
    ⟨hS.1.frame hA.domL fun q hq => fr q hq, fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inr (.inl hx.ls)), hLR⟩
  have hJ2 := hJ1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hleq⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩ := hJ2
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  have stat : Stat C { S with fe := s'.mem, keep := K } Lp Rl ns.size (slotOf N) cmp s'.mem s'.ffi (reN I N) (withNs fs ns) := {
    leq := hleq.frame hA.domL (.refl _) fun q hq => hm q fun x => by unfold NW at x; have := LeqOwn.nu hq; omega
    ct := fun c hc => by
      obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := reN I N) rfl (.refl _) ct c hc
      exact ⟨w, w1, { ctW_more q hle with
        pool := by rw [show poolE { S with fe := s'.mem, keep := K } = poolE S from congrArg BitVec.toNat ((hm _ (by unfold NW; decide)).trans (hcfg.fe _ (by unfold AreaG; decide)))]; exact q.pool }⟩
    cfg := ⟨cfg_step hcfg.toCfgTab hφ (.refl _) hL hL' fun q q1 q2 => hm q fun x => by unfold NW at x; omega, fun _ _ => rfl⟩
    more := hmo
    cls := fun c hc h0 => by
      obtain ⟨w, y, w1, w2, w3, w4, w5⟩ := hcls.c c hc h0
      refine ⟨w, y, (e32 c hc).trans w1, w2, w3, ?_, w5.imp id fun ⟨r, r1, r2⟩ => ⟨r, r1, CCls.later r2 more.later hk h0 (hhd c hc h0)⟩⟩
      have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
      exact (ld8_congr (ct _ (by unfold AreaCt; omega))).trans w4
    ci := fun c c' w a1 a2 a3 a4 a5 a6 => hcls.ci c c' w a1 a2 a3 a4 ((e32 c a1).symm.trans a5) ((e32 c' a2).symm.trans a6)
    ar := fun c hc h0 n hn => by
      obtain ⟨t, ht⟩ := hcls.ar c hc h0 n hn
      exact ⟨t, (Clsd.peelN hG hk _ _ (hhd c hc h0).ty).1.trans ht⟩
    nhi := hN1 }
  refine epre_later (L' := lvlSvc hctx hA.domL hX (slotOf N) { S with fe := s'.mem, keep := K }) hA.domL.reg h1 more hwf' eng hNr (fun n hn => by have := hN1 n hn; show (N n).toNat < _; omega) hN2 hR ⟨hev.hX, hev.dom, fun _ _ _ _ => rfl⟩
    hp.top ((hm _ fun x => by unfold NW at x; have e1 : GSS.toNat = 68719477760 := rfl; omega).trans hp.evm.ss) (hp.evm.hint.same hφ) ⟨⟨tb_later hJ1 more hp.wf eng stat, ?_⟩, ?_⟩
  · have q := hsip.keep (m' := s'.mem) (IdExt.refl I fs) (.refl _) rfl fun q hq => hm q fun x => by unfold NW at x; have := SipOwn.num hq; omega
    exact ⟨q.eq, q.ok, q.cnt, q.lt, q.prs⟩
  · exact hlsp.frame fun q hq => hm q fun x => by unfold NW at x; have := LspOwn.num hq; omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.EPre.grow
#print axioms ConPanqueque.Lift.Front.nodesOK_push
