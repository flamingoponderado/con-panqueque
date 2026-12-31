import ConPanqueque.Lift.Trial.BkFm
import ConPanqueque.Lift.Trial.BkRd

/-!
# Trial: the state of the block phase

**`Kx.Phs`**: what the functions of `checkBlock` find: the arrays of the block, the small map with the places of the
query telescope, the level parameters, the types of the formers at their telescopes, the telescope `es`.
**`Kx.Phs.move`**: it stays.  **`Kx.Phs.const`**: `q_const` with the parameters of the block.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The names of the block are names of the export.** -/
structure NmB (C : Ctx) (m : W → W) (nnm : Nat) (B : BlE) : Prop where
  ty : ∀ i, i < B.tys.length → ∀ w, ld32 C m (rwT i + 0) = some w → w.toNat < nnm
  ct : ∀ i, i < B.cts.length → ∀ w, ld32 C m (rwC i + 0) = some w → w.toNat < nnm
  lp : ∀ o, ld32 C m (rwT 0 + 16) = some o → ∀ j, j < B.lps.length → ∀ w, ld32 C m (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w → w.toNat < nnm

/-- The half words of the block that the phase keeps, but for the column of the formers' types. -/
def PhS (B : BlE) (pl : Nat) (b : W) : Prop := StA pl b ∨ RdS B pl b

/-- The cells that the phase keeps. -/
def PhC (q : W) : Prop := TbC q ∨ LpZ q ∨ ElZ q ∨ TlC q ∨ q = 68719478616 ∨ q = 292057776256 ∨ q = 292057776264

/-- Those of them that do not depend on the telescope. -/
def PhK (q : W) : Prop := TbC q ∨ LpZ q ∨ ElZ q ∨ q = 68719478616 ∨ q = 292057776256 ∨ q = 292057776264

theorem PhK.ph {q : W} (h : PhK q) : PhC q := h.imp id fun h => h.imp id fun h => h.imp id .inr

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The state of the block phase**: `F` is the small map, `cv` the types of the formers at their telescopes, `es` the
telescope of the queries, at `p` with room for `cap`. -/
structure Kx.Phs (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (F : Name → Nat → W) (cv : List Expr) (p : W) (cap : Nat) (es : List QE) : Prop where
  tab : x.Tab pl B
  nt0 : 0 < B.tys.length
  eT : ∀ t ∈ B.tys, t.lps = B.lps
  eC : ∀ c ∈ B.cts, c.lps = B.lps
  eN : ∀ c ∈ B.cts, c.np = B.np
  nb : NmB C s.mem G.nnm B
  im : x.Im F
  f1 : ∀ n, F n 1 = memF B.names n 1
  f8 : ∀ n, F n 8 = posW ((qC es).pos n)
  lps : x.Lps B.lps
  tg : ColF C s.mem 292059873280 52 B.rcs.length B.tgW
  ix : ColF C s.mem 292058824704 12 B.tys.length fun i => nw (ns.getD i 0)
  il : ∀ i, i < B.tys.length → ns.getD i 0 < 2 ^ 31
  cvl : cv.length = B.tys.length
  cv : ∀ i (h : i < cv.length), ∃ w, ld32 C s.mem (rwT i + 8) = some w ∧ x.D w cv[i]
  mb : ColF C s.mem 292066164736 48 B.cts.length fun j => posW (B.gm j)
  of : ColF C s.mem 292058824704 56 B.tys.length fun i => nw (pl + gpo B.gm B.cts.length i)
  ln : ColF C s.mem 292058824704 60 B.tys.length fun i => nw (gpu B.gm B.cts.length i).length
  pg : PolG C s.mem B.gm B.tys.length B.cts.length pl B.cts.length
  al : s.mem 292057776256 = nw pl
  na : s.mem 292057776264 = nw (gpo B.gm B.cts.length B.tys.length)
  bd : pl + B.cts.length ≤ 134217728
  elm : x.Elm B
  tl : x.Tl p cap es
  s0 : x.S0
  wc : x.Wc

variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

theorem PhC.ntb {q : W} (h : PhC q) : Pst q ∧ ¬ TbA q ∧ ¬ ImW q := by
  have h0 : Pst q ∧ ¬ TbA q ∧ ¬ (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∧ ¬ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) := by
    unfold PhC TbC LpZ ElZ TlC at h
    rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) | rfl | rfl | rfl <;> (unfold Pst TbA; decide)
  exact ⟨h0.1, h0.2.1, fun a => by have := ownIm a; omega⟩

/-- **The state stays**, with the types of the formers, the map and the telescope as they are now. -/
theorem Kx.Phs.moveG {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hZ : ∀ q, Z q → ¬ PhK q) (hS : ∀ b, S b → ¬ PhS B pl b)
    {cv' : List Expr} (hcl : cv'.length = B.tys.length) (hcv : ∀ i (h : i < cv'.length), ∃ w, ld32 C s'.mem (rwT i + 8) = some w ∧ y.D w cv'[i])
    {F' : Name → Nat → W} {p' : W} {cap' : Nat} {es' : List QE} (him : y.Im F') (hf1 : ∀ n, F' n 1 = memF B.names n 1) (hf8 : ∀ n, F' n 8 = posW ((qC es').pos n)) (htl : y.Tl p' cap' es') : y.Phs pl B ns F' cv' p' cap' es' := by
  have hnt := h.tab.ntl
  have hnr := h.tab.nrl
  have hnc := h.tab.ncl
  have cel : ∀ q, PhK q → s'.mem q = s.mem q := fun q hq => hl.cel hq.ph.ntb.1 hq.ph.ntb.2.1 fun q3 => hZ q q3 hq
  have sS : ∀ b, S b → ¬ StA pl b := fun b hb q => hS b hb (.inl q)
  have sR : ∀ b, S b → ¬ RdS B pl b := fun b hb q => hS b hb (.inr q)
  have hT0 : (292058824704 : W) = 292058824704 ∨ (292058824704 : W) = 292059873280 ∨ (292058824704 : W) = 292066164736 := .inl rfl
  have hTR : (292059873280 : W) = 292058824704 ∨ (292059873280 : W) = 292059873280 ∨ (292059873280 : W) = 292066164736 := .inr (.inl rfl)
  have hTC : (292066164736 : W) = 292058824704 ∨ (292066164736 : W) = 292059873280 ∨ (292066164736 : W) = 292066164736 := .inr (.inr rfl)
  have cT : ∀ {i} (o : W), i < B.tys.length → o.toNat < 64 → (rwT i + o).toNat = 292058824704 + 64 * i + o.toNat := fun {i} o hi ho => (row_num hT0 (by omega) (fun _ => by omega) ho).1
  have cR : ∀ {i} (o : W), i < B.rcs.length → o.toNat < 64 → (rwR i + o).toNat = 292059873280 + 64 * i + o.toNat := fun {i} o hi ho => (row_num hTR (by omega) (fun _ => by omega) ho).1
  have cC : ∀ {i} (o : W), i < B.cts.length → o.toNat < 64 → (rwC i + o).toNat = 292066164736 + 64 * i + o.toNat := fun {i} o hi ho => (row_num hTC (by omega) (fun q => absurd rfl q) ho).1
  have rd : ∀ b, StA pl b → ld32 C s'.mem b = ld32 C s.mem b := fun b hb => hl.hw b hb.num.1 hb.num.2.1 fun q => sS b q hb
  have aT : ∀ {i} (o : W) (o' : Nat), o.toNat = o' → (o' = 0 ∨ o' = 4 ∨ o' = 16 ∨ o' = 20 ∨ o' = 40) → i < B.tys.length → StA pl (rwT i + o) := fun {i} o o' e ho hi => .inl ⟨i, o', by omega, ho, by rw [cT o hi (by omega), e]⟩
  have aC : ∀ {i}, i < B.cts.length → StA pl (rwC i + 0) := fun {i} hi => .inr (.inr (.inl ⟨i, 0, by omega, .inl ⟨by omega, rfl⟩, by rw [cC 0 hi (by decide)]; rfl⟩))
  have lpT := h.tab.ty 0 h.nt0
  have elp : (B.tys[0]'h.nt0).lps = B.lps := by unfold BlE.lps; rw [BlE.tv0 h.nt0]; rfl
  refine { tab := hl.tab h.tab (fun q hq => fun c => hZ q hq (.inl c)) sS, nt0 := h.nt0, eT := h.eT, eC := h.eC, eN := h.eN
           nb := ⟨fun i hi w hw => h.nb.ty i hi w ((rd _ (aT 0 0 rfl (.inl rfl) hi)).symm.trans hw), fun i hi w hw => h.nb.ct i hi w ((rd _ (aC hi)).symm.trans hw), fun o ho j hj w hw => ?_⟩
           im := him, f1 := hf1, f8 := hf8
           lps := hl.lps h.lps (fun q hq c => hZ q hq (.inr (.inl c))) fun q => sS _ q (aT 16 16 rfl (by omega) h.nt0)
           tg := h.tg.move hl hTR (by omega) (fun _ => hnr) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inl ⟨i, hi, cR 52 hi (by decide)⟩)
           ix := h.ix.move hl hT0 (by omega) (fun _ => hnt) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inl ⟨i, hi, cT 12 hi (by decide)⟩))
           il := h.il, cvl := hcl
           cv := hcv
           mb := h.mb.move hl hTC (by omega) (fun q => absurd rfl q) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inr (.inl ⟨i, hi, cC 48 hi (by decide)⟩)))
           of := h.of.move hl hT0 (by omega) (fun _ => hnt) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inr (.inr (.inl (.inl ⟨i, hi, cT 56 hi (by decide)⟩)))))
           ln := h.ln.move hl hT0 (by omega) (fun _ => hnt) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inr (.inr (.inl (.inr ⟨i, hi, cT 60 hi (by decide)⟩)))))
           pg := h.pg.move (Nat.le_refl _) h.bd hl fun b hb q => sR _ hb (.inr (.inr (.inr (.inr q))))
           al := (cel _ (by unfold PhK; simp)).trans h.al, na := (cel _ (by unfold PhK; simp)).trans h.na, bd := h.bd
           elm := ⟨(cel _ (.inr (.inr (.inl (.inl rfl))))).trans h.elm.lg, fun e he => ?_, fun he => ?_⟩
           tl := htl
           s0 := hl.le.s0 (fun q => q.elim (fun q => hZ _ q (.inr (.inr (.inr (.inl rfl))))) fun q => absurd q (by unfold TbA; decide)) h.s0
           wc := hl.le.wc h.wc }
  · have ho := (rd _ (aT 16 16 rfl (by omega) h.nt0)).symm.trans ho
    refine h.nb.lp o ho j hj w ((rd _ ?_).symm.trans hw)
    obtain ⟨o', n, l1, -, k, rfl, -, l3, -⟩ := lpT.lp
    obtain rfl : o = nw k := Option.some.inj (ho.symm.trans l1)
    rw [elp] at l3
    have := h.bd
    rw [pl_add (o := k) (j := j) (by omega)]
    exact .inr (.inr (.inr (.inr ⟨k + j, by omega, by omega, pl_at (by omega)⟩)))
  · obtain ⟨e1, e2⟩ := h.elm.el e he
    rw [cel _ (.inr (.inr (.inl (.inr (.inl rfl))))), cel _ (.inr (.inr (.inl (.inr (.inr rfl)))))]
    exact ⟨hl.nm e1, hl.le.lv e2⟩
  · obtain ⟨e1, e2⟩ := h.elm.no he
    exact ⟨(cel _ (.inr (.inr (.inl (.inr (.inl rfl)))))).trans e1, (cel _ (.inr (.inr (.inl (.inr (.inr rfl)))))).trans e2⟩

/-- **The state stays**, with the types of the formers as they are now. -/
theorem Kx.Phs.moveS {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ PhC q ∧ ¬ ImW q) (hS : ∀ b, S b → ¬ PhS B pl b)
    {cv' : List Expr} (hcl : cv'.length = B.tys.length) (hcv : ∀ i (h : i < cv'.length), ∃ w, ld32 C s'.mem (rwT i + 8) = some w ∧ y.D w cv'[i]) : y.Phs pl B ns F cv' p cap es :=
  h.moveG hl (fun q hq c => (hZ q hq).1 c.ph) hS hcl hcv (hl.im h.im fun q hq => (hZ q hq).2) h.f1 h.f8
    (h.tl.move hl.le (Nat.le_trans h.tl.pl.2.2 hk) fun a ha c => ha.elim (fun ha => (hZ a ha).1 (.inr (.inr (.inr (.inl c))))) fun ha => (PhC.ntb (.inr (.inr (.inr (.inl c))))).2.1 ha)

/-- **The state stays.** -/
theorem Kx.Phs.move {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ PhC q ∧ ¬ ImW q) (hS : ∀ b, S b → ¬ PhS B pl b ∧ ¬ Col 292058824704 8 B.tys.length b) :
    y.Phs pl B ns F cv p cap es := h.moveS hl hk hZ (fun b hb => (hS b hb).1) h.cvl fun i hi => by
  have hnt := h.tab.ntl
  have hi' : i < B.tys.length := h.cvl ▸ hi
  obtain ⟨w, w1, w2⟩ := h.cv i hi
  have n := row_num (T := 292058824704) (i := i) (o := 8) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
  exact ⟨w, (hl.hw _ (n.2.1 (by decide)) n.2.2 fun q => (hS _ q).2 ⟨i, hi', n.1⟩).trans w1, hl.den w2⟩

/-- After a step that leaves the tables and the cells of the phase alone. -/
theorem Kx.Phs.le {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q) : y.Phs pl B ns F cv p cap es :=
  h.move (hl.lt (S := fun _ => False) fun q hq => (hZ q hq).2.2) hk (fun q hq => ⟨(hZ q hq).1, (hZ q hq).2.1⟩) fun _ q => q.elim

theorem Kx.Phs.no {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {y : Kx V G g0 s'} (hl : x.Le x.top NoW y) : y.Phs pl B ns F cv p cap es := h.le hl (Nat.le_refl _) fun _ q => q.elim

/-- **The level parameters of the block, for `q_const`.** -/
theorem Kx.Phs.lpb {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) : ∃ Lp : List W, nms x.Q.fs.atoms Lp = B.lps ∧ LpB C s.mem (s.mem 292057776192) (s.mem 292057776200) Lp ∧ (∀ w ∈ Lp, w.toNat < G.nnm) ∧
    ∀ i, i < Lp.length → PoW (align8 (ad4 (s.mem 292057776192) i)) := by
  have hbd := h.bd
  have lpT := h.tab.ty 0 h.nt0
  have elp : (B.tys[0]'h.nt0).lps = B.lps := by unfold BlE.lps; rw [BlE.tv0 h.nt0]; rfl
  obtain ⟨o, o1, o2⟩ := h.lps.ptr
  obtain ⟨o', n, l1, l2, l3⟩ := lpT.lp
  obtain rfl : o = o' := Option.some.inj (o1.symm.trans l1)
  rw [elp] at l3
  obtain ⟨-, m2, m3, m4, m5, m6⟩ := l3.pl h.tab.pll
  have ch : ∀ j : Fin B.lps.length, ∃ w, ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ x.Nm w B.lps[j.1] := fun j => m6 j.1 j.2
  let Lp : List W := List.ofFn fun j => Classical.choose (ch j)
  have hln : Lp.length = B.lps.length := List.length_ofFn
  have hLp : ∀ j (h1 : j < Lp.length) (h2 : j < B.lps.length), ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some Lp[j] ∧ x.Nm Lp[j] B.lps[j] := fun j h1 h2 => by
    rw [List.getElem_ofFn]; exact Classical.choose_spec (ch ⟨j, h2⟩)
  have po : ∀ i, i < Lp.length → PoW (align8 (ad4 (s.mem 292057776192) i)) := fun i hi => by
    rw [o2]
    have := align8_toNat (ad4 (292326211584 + o <<< (2 : Nat)) i)
    rw [ad4_toNat (by omega)] at this
    unfold PoW; omega
  refine ⟨Lp, List.ext_getElem (by unfold nms; rw [List.length_map, hln]) fun j h1 h2 => ?_, ⟨⟨by rw [o2]; omega, fun i hi => ?_⟩, by rw [h.lps.nlp, nw_toNat (by omega), hln], by rw [o2]; exact m3, by omega, fun i hi q => ?_⟩, fun w hw => ?_, po⟩
  · have h1 : j < Lp.length := by unfold nms at h1; rw [List.length_map] at h1; exact h1
    obtain ⟨i, i1, i2, i3⟩ := (hLp j h1 h2).2
    have e : (nms x.Q.fs.atoms Lp)[j]'(by unfold nms; rw [List.length_map]; exact h1) = x.Q.fs.atoms.name (Lp[j]).toNat := List.getElem_map ..
    rw [e, i1, nw_toNat (by omega)]; exact i3
  · rw [o2]; exact (hLp i hi (by omega)).1
  · exact q.nbv (by have := po i hi; unfold PoW at this; unfold BvW; omega)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact h.nb.lp o o1 j (by omega) _ (hLp j hj (by omega)).1

theorem Fd_q_const (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 99, 111, 110, 115, 116]) [a, b, c, d] = Nm.l_q_const C a b c d := by unfold Fd; rw [Nm.F_q_const hctx]; rfl

theorem CsZ.ph {q : W} (h : CsZ q) : ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q := by
  have h0 : ¬ PhC q ∧ ¬ TbA q ∧ ¬ (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∧ ¬ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) := by
    unfold CsZ QsW at h
    rcases h with rfl | rfl | rfl <;> (unfold PhC TbC LpZ ElZ TlC TbA; decide)
  exact ⟨h0.1, fun a => by have := ownIm a; omega, h0.2.1⟩

/-- **A constant with the parameters of the block is checked.** -/
theorem Kx.Phs.const {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) (Y : Gy G) {c ty : W} {n : Name} {t : Expr} (hc : x.Nm c n) (hcn : c.toNat < G.nnm) (hd : x.D ty t) :
    wp (Nm.l_q_const C c ty (s.mem 292057776192) (s.mem 292057776200)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top CsZ y ∧ y.Phs pl B ns F cv p cap es ∧ CvS G.env n B.lps t ∧ (∃ Lp, QB y (qC es) (qT es) p (s.mem 292057776192) (s.mem 292057776200) Lp) ∧ ∀ m, y.P m → x.P m ∧ CvQ G.env m.M (qC es) (qT es) B.lps t) X s := by
  obtain ⟨j, rfl, j1, rfl⟩ := hc
  obtain ⟨Lp, l1, l2, l3, l4⟩ := h.lpb
  rw [nw_toNat (by omega)] at hcn
  have st : ∀ i, i < Lp.length → x.Sty (align8 (ad4 (s.mem 292057776192) i)) := fun i hi => .inr (.inr (l4 i hi))
  refine (x.qConst Y h.wc h.tl h.im h.f8 h.s0 hcn hd l2 l3 (fun i hi => (st i hi).kpa) st fun i hi q => ?_).imp (fun _ s1 ⟨y, y1, y2, y4, y3⟩ => ?_) fun _ _ _ q => q
  · have := l4 i hi
    unfold PoW at this; unfold CsZ QsW at q
    rcases q with q | q | q <;> (rw [q] at this; revert this; decide)
  · rw [l1] at y2 y3
    exact ⟨y, y1, h.le y1 (Nat.le_refl _) fun q hq => hq.ph, y2, ⟨Lp, y4⟩, y3⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phs.const
