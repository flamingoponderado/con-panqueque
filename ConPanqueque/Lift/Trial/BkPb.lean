import ConPanqueque.Lift.Trial.BkMp

/-!
# Trial: the block before the phase

**`Kx.Phb`**: what `Kx.Phs` says of the block's rows, without the small map, the formers' types and the telescope of the queries.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The rows of the block.** -/
structure Kx.Phb (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) : Prop where
  tab : x.Tab pl B
  nt0 : 0 < B.tys.length
  eT : ∀ t ∈ B.tys, t.lps = B.lps
  eC : ∀ c ∈ B.cts, c.lps = B.lps
  eN : ∀ c ∈ B.cts, c.np = B.np
  nb : NmB C s.mem G.nnm B
  lps : x.Lps B.lps
  tg : ColF C s.mem 292059873280 52 B.rcs.length B.tgW
  ix : ColF C s.mem 292058824704 12 B.tys.length fun i => nw (ns.getD i 0)
  il : ∀ i, i < B.tys.length → ns.getD i 0 < 2 ^ 31
  mb : ColF C s.mem 292066164736 48 B.cts.length fun j => posW (B.gm j)
  of : ColF C s.mem 292058824704 56 B.tys.length fun i => nw (pl + gpo B.gm B.cts.length i)
  ln : ColF C s.mem 292058824704 60 B.tys.length fun i => nw (gpu B.gm B.cts.length i).length
  pg : PolG C s.mem B.gm B.tys.length B.cts.length pl B.cts.length
  al : s.mem 292057776256 = nw pl
  na : s.mem 292057776264 = nw (gpo B.gm B.cts.length B.tys.length)
  bd : pl + B.cts.length ≤ 134217728
  elm : x.Elm B
  s0 : x.S0
  wc : x.Wc

variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

/-- **The rows stay.** -/
theorem Kx.Phb.move {x : Kx V G g0 s} (h : x.Phb pl B ns) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hZ : ∀ q, Z q → ¬ PhK q) (hS : ∀ b, S b → ¬ PhS B pl b) : y.Phb pl B ns := by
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
           lps := hl.lps h.lps (fun q hq c => hZ q hq (.inr (.inl c))) fun q => sS _ q (aT 16 16 rfl (by omega) h.nt0)
           tg := h.tg.move hl hTR (by omega) (fun _ => hnr) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inl ⟨i, hi, cR 52 hi (by decide)⟩)
           ix := h.ix.move hl hT0 (by omega) (fun _ => hnt) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inl ⟨i, hi, cT 12 hi (by decide)⟩))
           il := h.il
           mb := h.mb.move hl hTC (by omega) (fun q => absurd rfl q) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inr (.inl ⟨i, hi, cC 48 hi (by decide)⟩)))
           of := h.of.move hl hT0 (by omega) (fun _ => hnt) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inr (.inr (.inl (.inl ⟨i, hi, cT 56 hi (by decide)⟩)))))
           ln := h.ln.move hl hT0 (by omega) (fun _ => hnt) ⟨by decide, by decide⟩ fun i hi q => sR _ q (.inr (.inr (.inr (.inl (.inr ⟨i, hi, cT 60 hi (by decide)⟩)))))
           pg := h.pg.move (Nat.le_refl _) h.bd hl fun b hb q => sR _ hb (.inr (.inr (.inr (.inr q))))
           al := (cel _ (by unfold PhK; simp)).trans h.al, na := (cel _ (by unfold PhK; simp)).trans h.na, bd := h.bd
           elm := ⟨(cel _ (.inr (.inr (.inl (.inl rfl))))).trans h.elm.lg, fun e he => ?_, fun he => ?_⟩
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

/-- After a step that leaves the tables and the cells of the phase alone. -/
theorem Kx.Phb.le {x : Kx V G g0 s} (h : x.Phb pl B ns) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ PhK q ∧ ¬ TbA q) : y.Phb pl B ns :=
  h.move (hl.lt (S := fun _ => False) fun q hq => (hZ q hq).2) (fun q hq => (hZ q hq).1) fun _ q => q.elim

theorem Kx.Phb.no {x : Kx V G g0 s} (h : x.Phb pl B ns) {k : Nat} {y : Kx V G g0 s'} (hl : x.Le k NoW y) : y.Phb pl B ns := h.le hl fun _ q => q.elim

/-- **The phase begins.** -/
theorem Kx.Phb.phs {x : Kx V G g0 s} (h : x.Phb pl B ns) (him : x.Im F) (hf1 : ∀ n, F n 1 = memF B.names n 1) (hf8 : ∀ n, F n 8 = posW ((qC es).pos n)) (hcl : cv.length = B.tys.length)
    (hcv : ∀ i (h : i < cv.length), ∃ w, ld32 C s.mem (rwT i + 8) = some w ∧ x.D w cv[i]) (htl : x.Tl p cap es) : x.Phs pl B ns F cv p cap es :=
  { tab := h.tab, nt0 := h.nt0, eT := h.eT, eC := h.eC, eN := h.eN, nb := h.nb, im := him, f1 := hf1, f8 := hf8, lps := h.lps, tg := h.tg, ix := h.ix, il := h.il, cvl := hcl, cv := hcv
    mb := h.mb, of := h.of, ln := h.ln, pg := h.pg, al := h.al, na := h.na, bd := h.bd, elm := h.elm, tl := htl, s0 := h.s0, wc := h.wc }
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.move
#print axioms ConPanqueque.Lift.Front.Kx.Phb.phs
