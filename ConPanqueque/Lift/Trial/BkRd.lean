import ConPanqueque.Lift.Trial.BkR5

/-!
# Trial: the block is read

**`Kx.rdBlock`**: `ind_read_block` leaves the shape that con-leche's `readBlock` reads (`Kx.Shp`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The cells that the reader writes. -/
def RdZ (q : W) : Prop := NmZ q ∨ LpZ q ∨ SrZ q ∨ GrZ q ∨ ElZ q

theorem RdZ.ntb {q : W} (h : RdZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with h | h | h | h | h <;> exact h.ntb

/-- The half words of the rows that the reader writes. -/
def RdS (B : BlE) (pl : Nat) (b : W) : Prop := Col 292059873280 52 B.rcs.length b ∨ Col 292058824704 12 B.tys.length b ∨ GrS B pl b

theorem RdS.sta {B : BlE} {pl : Nat} {b : W} (hnt : B.tys.length ≤ 16384) (hnr : B.rcs.length ≤ 16384) (hnc : B.cts.length ≤ 65536) (h : RdS B pl b) : ¬ StA pl b := by
  rcases h with h | h | h
  · exact colR_sta hnr h
  · exact colT_sta hnt (.inl rfl) h
  · exact h.sta hnt hnc

theorem RdS.r16 {B : BlE} {pl : Nat} : ¬ RdS B pl (rwT 0 + 16) := by
  have e : (rwT 0 + 16 : W).toNat = 292058824720 := by decide
  rintro (⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | (⟨i, _, h⟩ | ⟨i, _, h⟩) | ⟨o, _, _, h⟩) <;> omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The shape of the block `B` in memory.** -/
structure Kx.Shp (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) : Prop where
  tab : x.Tab pl B
  nt0 : 0 < B.tys.length
  nr0 : 0 < B.rcs.length
  eT : ∀ t ∈ B.tys, t.lps = B.lps
  eN : ∀ c ∈ B.cts, c.np = B.np
  eC : ∀ c ∈ B.cts, c.lps = B.lps
  cnt : B.CntOk B.tys.length ns
  rd : readBlock B.np B.block = .ok (B.shp ns)
  im : x.Im (memF B.names)
  mn : x.Nma (s.mem 292057776272) B.names
  lps : x.Lps B.lps
  tg : ColF C s.mem 292059873280 52 B.rcs.length B.tgW
  ix : ColF C s.mem 292058824704 12 B.tys.length fun i => nw (ns.getD i 0)
  srt : x.Lv (s.mem 292057776224) (B.srt ns)
  prp : s.mem 292057776232 = if Level.isEquiv (B.srt ns) .zero = true then 1 else 0
  gp : GpR C s.mem B pl
  elm : x.Elm B

theorem Kx.Lt.nma {Z S : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} (h : x.Lt k Z S y) (hk : x.top ≤ k) {ns : List Name} (hn : x.Nma (s.mem 292057776272) ns) (hz : ¬ Z 292057776272) : y.Nma (s'.mem 292057776272) ns := by
  rw [h.cel (by unfold Pst; decide) (by unfold TbA; decide) hz]
  exact h.le.nma hn hk

theorem Kx.Lt.im {Z S : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} (h : x.Lt k Z S y) {F : Name → Nat → W} (hm : x.Im F) (hz : ∀ q, Z q → ¬ ImW q) : y.Im F :=
  h.le.im hm fun q hq => hq.elim (hz q) fun a b => b.ntb.1 a

theorem imNum {q : W} (h : 292057776128 ≤ q.toNat) : ¬ ImW q := fun x => by have := ownIm x; omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_read_block`** reads as `readBlock`. -/
theorem Kx.rdBlock (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (him : x.Im fun _ _ => 0) (hP : s.mem 292057776160 = nw pl) (hC : x.CtL B) :
    wp (Nm.l_ind_read_block C) (fun _ s' => ∃ (y : Kx V G g0 s') (ns : List Nat), x.Lt x.top RdZ (RdS B pl) y ∧ y.Shp pl B ns) X s := by
  have hnt := hT.ntl
  have hnr := hT.nrl
  have hnc := hT.ncl
  have hT0 : (292058824704 : W) = 292058824704 ∨ (292058824704 : W) = 292059873280 ∨ (292058824704 : W) = 292066164736 := .inl rfl
  have hTR : (292059873280 : W) = 292058824704 ∨ (292059873280 : W) = 292059873280 ∨ (292059873280 : W) = 292066164736 := .inr (.inl rfl)
  have hTC : (292066164736 : W) = 292058824704 ∨ (292066164736 : W) = 292059873280 ∨ (292066164736 : W) = 292066164736 := .inr (.inr rfl)
  have ld : ∀ (a : W) (s : St σ), a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → ld64 C s.mem a = some (s.mem a) := fun a s h1 h2 h3 => ld64_dom (G.hA a h1 h2 h3)
  dsimp only [Nm.l_ind_read_block, Nm.s_ind_read_block]
  refine wp_ev (ld _ s (by decide) (by decide) (by decide)) (wp_ev (ld _ s (by decide) (by decide) (by decide)) (wp_ev (ld _ s (by decide) (by decide) (by decide)) (wp_ev (ld _ s (by decide) (by decide) (by decide)) ?_)))
  rw [hT.nt, hT.nc, hT.nr, hT.np]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => wp_retS ?_
  have h0 : 0 < B.tys.length := Nat.pos_of_ne_zero fun q => q1 (by rw [q]; rfl)
  have hr0 : 0 < B.rcs.length := Nat.pos_of_ne_zero fun q => q2 (by rw [q]; rfl)
  refine wp_seqS (rd_names x hT him fun s1 a a1 a2 a3 => ?_)
  have xa : x.Lt x.top RdZ (RdS B pl) a := (a1.lt fun q hq => hq.ntb.1).mono (Nat.le_refl _) (fun q h => .inl h) fun _ h => h
  have aT := xa.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  refine rd_lps a aT h0 fun s2 b b1 b2 => ?_
  have ab : a.Lt a.top LpZ (RdS B pl) b := b1.lt fun q hq => hq.ntb.1
  have xb := xa.trans (ab.mono (Nat.le_refl _) (fun q h => .inr (.inl h)) fun _ h => h) a1.top
  have bI := ab.im a2 fun q hq => imNum (by rcases hq with rfl | rfl | rfl | rfl <;> decide)
  have bN := ab.nma (Nat.le_refl _) a3 (by unfold LpZ; decide)
  show wp (PM.call (Nm.l_xalloc C ((nw B.tys.length + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nw_succ]
  refine wp_call ((b.dec.room (n := B.tys.length + 1) (by omega)).imp (fun p s3 ⟨z, z1, z2, z3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have z2 : p.toNat = b.top := z2
  have hpb : b.top ≤ p.toNat / 8 * 8 := by have := b.t8; omega
  have bz : b.Le b.top NoW z := (b.le_dec (k := b.top)).trans z1 (Nat.le_refl _)
  refine wp_seqS (wp_popS (rd_zero z (by omega) z3 (fun _ _ => rfl) fun s4 c c1 c2 c3 => ?_))
  have bc : b.Le b.top NoW c := bz.trans ((c1 NoW).mono hpb fun _ h => h) (Nat.le_refl _)
  have xc := xb.trans (bc.ltN (Z := RdZ) (S := RdS B pl)) xb.top
  have cT := xc.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  have cI := bc.im bI noImW
  refine wp_seqS (rd_tgt c cT (cI.mem fun n => rfl) c3 hpb bc.top fun s5 d d1 d2 d3 => ?_)
  have cd : c.Lt b.top NoW (RdS B pl) d := d1.mono (Nat.le_refl _) (fun _ h => h) fun _ h => .inl h
  have xd := xc.trans (cd.mono (Nat.le_refl _) (fun _ h => h.elim) fun _ h => h) xb.top
  have dT := xd.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  refine wp_seqS (rd_cnt d dT d3 (Nat.le_trans bc.top d1.top) fun s6 e ns e1 e2 e3 => ?_)
  have de : d.Lt b.top NoW (RdS B pl) e := e1.mono (Nat.le_refl _) (fun _ h => h) fun _ h => .inr (.inl h)
  have be : b.Lt b.top NoW (RdS B pl) e := (bc.ltN.trans cd (Nat.le_refl _)).trans de (Nat.le_refl _)
  have xe := xb.trans (be.mono (Nat.le_refl _) (fun _ h => h.elim) fun _ h => h) xb.top
  have eT := xe.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  have eI := be.im bI noImW
  have eN := be.nma (Nat.le_refl _) bN id
  have eL : e.Lps B.lps := be.lps b2 (fun _ h => h.elim) RdS.r16
  have eG : ColF C s6.mem 292059873280 52 B.rcs.length B.tgW := d2.move e1 hTR (by omega) (fun _ => hnr) (by decide) fun i hi ⟨j, j1, j2⟩ => by
    have r1 := (row_num (T := 292059873280) (i := i) (o := 52) hTR (by omega) (fun _ => by omega) (by decide)).1
    have a0 : (292059873280 : W).toNat = 292059873280 := rfl
    omega
  have eC : e.CtL B := fun i hi => by
    obtain ⟨w, w1, w2⟩ := hC i hi
    obtain ⟨r1, r2, r3⟩ := row_num (T := 292066164736) (i := i) (o := 44) hTC (by omega) (fun q => absurd rfl q) (by decide)
    have r1 : (rwC i + 44).toNat = _ := r1
    have a0 : (292066164736 : W).toNat = 292066164736 := rfl
    have a1 : (44 : W).toNat = 44 := rfl
    exact ⟨w, (xe.hw _ (r2 (by decide)) r3 (by rintro (⟨i, _, h⟩ | ⟨i, _, h⟩ | ⟨i, _, h⟩ | (⟨i, _, h⟩ | ⟨i, _, h⟩) | ⟨o, _, _, h⟩) <;> omega)).trans w1, xe.le.nms w2⟩
  refine rd_agr e eT eL.nms eC fun s7 f f1 f2 f3 f4 => ?_
  have ef : e.Lt e.top NoW (RdS B pl) f := f1.ltN
  have xf := xe.trans (ef.mono (Nat.le_refl _) (fun _ h => h.elim) fun _ h => h) xe.top
  have fT := xf.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  have fX := e3.move (f1.ltN (Z := NoW) (S := fun _ => False)) hT0 (by omega) (fun _ => hnt) (by decide) fun _ _ h => h
  have fG := eG.move (f1.ltN (Z := NoW) (S := fun _ => False)) hTR (by omega) (fun _ => hnr) (by decide) fun _ _ h => h
  refine rd_srt f fT h0 (e2.2 0 h0).2 fX fun s8 g g1 g2 g3 => ?_
  have fg : f.Lt f.top SrZ (fun _ => False) g := g1.lt fun q hq => hq.ntb.1
  have xg := xf.trans (fg.mono (Nat.le_refl _) (fun _ h => .inr (.inr (.inl h))) fun _ h => h.elim) xf.top
  have gT := xg.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  have eg : e.Lt e.top SrZ (fun _ => False) g := (f1.ltN (Z := SrZ) (S := fun _ => False)).trans fg f1.top
  have gI := eg.im eI fun q hq => imNum (by rcases hq with rfl | rfl <;> decide)
  have gN := eg.nma (Nat.le_refl _) eN (by unfold SrZ; decide)
  have gL : g.Lps B.lps := eg.lps eL (fun q h h' => by rcases h with rfl | rfl <;> (revert h'; unfold LpZ; decide)) id
  have gX := fX.move fg hT0 (by omega) (fun _ => hnt) (by decide) fun _ _ h => h
  have gG := fG.move fg hTR (by omega) (fun _ => hnr) (by decide) fun _ _ h => h
  have p1 : Pst (292057776160 : W) := by unfold Pst; decide
  have p2 : ¬ TbA (292057776160 : W) := by unfold TbA; decide
  have gP : s8.mem 292057776160 = nw pl := (g1.ps _ p1 (by unfold SrZ; decide)).trans ((f1.ps _ p1 id).trans ((be.cel p1 p2 id).trans ((b1.ps _ p1 (by unfold LpZ; decide)).trans
    ((a1.ps _ p1 fun h => h.elim (by decide) (imNum (by decide))).trans hP))))
  refine rd_grp g gT h0 (gI.mem fun n => rfl) gL.lsv gP fun s9 h h1 h2 => ?_
  have xh := xg.trans (h1.mono (Nat.le_refl _) (fun _ h => .inr (.inr (.inr (.inl h)))) fun _ h => .inr (.inr h)) xg.top
  have hT' := xh.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
  have hL : h.Lps B.lps := h1.lps gL (fun q h h' => by rcases h with rfl | rfl | rfl <;> (revert h'; unfold LpZ; decide)) fun q => RdS.r16 (.inr (.inr q))
  refine rd_elim h hT' h0 hr0 hL fun s10 t t1 t2 => wp_pure ?_
  have ht : h.Lt h.top ElZ (fun _ => False) t := t1.lt fun q hq => hq.ntb.1
  have gt : g.Lt g.top (fun q => GrZ q ∨ ElZ q) (GrS B pl) t := (h1.mono (Nat.le_refl _) (fun _ => .inl) fun _ h => h).trans (ht.mono (Nat.le_refl _) (fun _ => .inr) fun _ h => h.elim) h1.top
  have xt := xh.trans (ht.mono (Nat.le_refl _) (fun _ h => .inr (.inr (.inr (.inr h)))) fun _ h => h.elim) xh.top
  have c224 : s10.mem 292057776224 = s8.mem 292057776224 := gt.cel (by unfold Pst; decide) (by unfold TbA; decide) (by unfold GrZ ElZ; decide)
  have c232 : s10.mem 292057776232 = s8.mem 292057776232 := gt.cel (by unfold Pst; decide) (by unfold TbA; decide) (by unfold GrZ ElZ; decide)
  have cg : ∀ q, GrZ q → s10.mem q = s9.mem q := fun q hq => t1.ps q (by rcases hq with rfl | rfl | rfl <;> (unfold Pst; decide)) (by rcases hq with rfl | rfl | rfl <;> (unfold ElZ; decide))
  refine ⟨t, ns, xt, ?_⟩
  exact {
    tab := xt.tab hT (fun q hq => hq.ntb.2) fun b hb => hb.sta hnt hnr hnc
    nt0 := h0
    nr0 := hr0
    eT := f2
    eN := f3
    eC := f4
    cnt := e2
    rd := B.read ns (List.ne_nil_of_length_pos h0) (List.ne_nil_of_length_pos hr0) e2.1 (fun i hi => (e2.2 i hi).1) f2 f3 f4
    im := gt.im gI fun q hq => imNum (by rcases hq with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide)
    mn := gt.nma (Nat.le_refl _) gN (by unfold GrZ ElZ; decide)
    lps := gt.lps gL (fun q h h' => by rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> (revert h'; unfold LpZ; decide)) fun q => RdS.r16 (.inr (.inr q))
    tg := gG.move gt hTR (by omega) (fun _ => hnr) (by decide) fun i hi q => by
      have r1 := (row_num (T := 292059873280) (i := i) (o := 52) hTR (by omega) (fun _ => by omega) (by decide)).1
      have a0 : (292059873280 : W).toNat = 292059873280 := rfl
      have a1 : (52 : W).toNat = 52 := rfl
      rcases q with ⟨i, _, h⟩ | (⟨i, _, h⟩ | ⟨i, _, h⟩) | ⟨o, _, _, h⟩ <;> omega
    ix := gX.move gt hT0 (by omega) (fun _ => hnt) (by decide) fun i hi q => by
      have r1 := (row_num (T := 292058824704) (i := i) (o := 12) hT0 (by omega) (fun _ => by omega) (by decide)).1
      have a0 : (292058824704 : W).toNat = 292058824704 := rfl
      have a1 : (12 : W).toNat = 12 := rfl
      rcases q with ⟨i, _, h⟩ | (⟨i, _, h⟩ | ⟨i, _, h⟩) | ⟨o, _, _, h⟩ <;> omega
    srt := by rw [c224]; exact gt.le.lv g2
    prp := c232.trans g3
    gp := ⟨h2.mb.move ht hTC hnc (fun q => absurd rfl q) (by decide) fun _ _ h => h, h2.of.move ht hT0 (by omega) (fun _ => hnt) (by decide) fun _ _ h => h, h2.ln.move ht hT0 (by omega) (fun _ => hnt) (by decide) fun _ _ h => h,
      h2.el.move (Nat.le_refl _) h2.bd ht fun _ h => h.elim, (cg _ (.inl rfl)).trans h2.al, (cg _ (.inr (.inl rfl))).trans h2.na, (cg _ (.inr (.inr rfl))).trans h2.pl, h2.bd⟩
    elm := t2 }
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.rdBlock
