import ConPanqueque.Lift.Trial.RcQt3
import ConPanqueque.Lift.Trial.RcP1

/-!
# Trial: the second reading of a saved record

**`lnAt_uniq`**: the line at an address, and what con-leche reads in it, are determined by the memory: the second reading sees the record that the first one saw.
**`rread3_wp`**: `fe_rread` in the third phase, by the kind of the saved record.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type}

theorem ats_uniq {f : Nat → Nat} : ∀ {l l' : List UInt8} {e : Nat}, Ats f e (l ++ [10]) → Ats f e (l' ++ [10]) → (10 : UInt8) ∉ l → (10 : UInt8) ∉ l' → l = l' := by
  have hd : ∀ {x : UInt8} {k : List UInt8} {e : Nat}, Ats f e (x :: k) → f e = x.toNat := fun q => q 0 (Nat.succ_pos _)
  have tl : ∀ {x : UInt8} {k : List UInt8} {e : Nat}, Ats f e (x :: k) → Ats f (e + 1) k := fun {x k e} q i hi => by
    have := q (i + 1) (Nat.succ_lt_succ hi)
    rw [show e + 1 + i = e + (i + 1) from by omega, this]; rfl
  intro l
  induction l with
  | nil =>
    intro l' e h h' _ n'
    cases l' with
    | nil => rfl
    | cons y l' => exact absurd (by rw [UInt8.toNat_inj.mp ((hd h).symm.trans (hd h'))]; exact List.mem_cons_self ..) n'
  | cons x l ih =>
    intro l' e h h' n n'
    cases l' with
    | nil => exact absurd (by rw [UInt8.toNat_inj.mp ((hd h').symm.trans (hd h))]; exact List.mem_cons_self ..) n
    | cons y l' =>
      rw [UInt8.toNat_inj.mp ((hd h).symm.trans (hd h')), ih (tl h) (tl h') (fun c => n (List.mem_cons_of_mem _ c)) fun c => n' (List.mem_cons_of_mem _ c)]

theorem lnAt_uniq {m : W → W} {p : W} {l l' : List UInt8} {r r' : LineRec} (h : LnAt m p l r) (h' : LnAt m p l' r') : l' = l ∧ r' = r := by
  obtain rfl := ats_uniq h.ats h'.ats h.nl h'.nl
  exact ⟨rfl, Option.some.inj (h'.rc.symm.trans h.rc)⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z b e : Nat} {s : St σ} {Q : W → St σ → Prop}

/-- **The second reading**, by the kind; an inductive block's is asked for. -/
theorem rread3_wp (hctx : CtxOK C Nm.prog Nm.exns) (h : RcC C X RcS p n z s) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h0 : P3 s.mem b e) {kd : W} {l : List UInt8} {d : DeclRec} (hl : LnAt s.mem p l (.decl d))
    (hI : kd = 6 → wp (Nm.l_fe_r_ind C p) Q X s.dec)
    (hT : ∀ cv v s', d = .thm cv v → DcL C RcS p s.dec s' l cv d → v < 100000000000000 → wp (Nm.l_fe_decl C 3 0 (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) 0 0) (fun _ => Q (p + nw (l.length + 1))) X s')
    (hD : ∀ cv v hh y r f s', d = .defn cv v hh y → DcL C RcS p s.dec s' l cv d → v < 100000000000000 → RkOf hh r f →
      wp (Nm.l_fe_decl C 2 (if y = "safe" then 0 else 1) (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) r f) (fun _ => Q (p + nw (l.length + 1))) X s')
    (hO : ∀ cv v (u : Bool) s', d = .opaq cv v u → DcL C RcS p s.dec s' l cv d → v < 100000000000000 →
      wp (Nm.l_fe_decl C 7 (if u then 1 else 0) (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) 0 0) (fun _ => Q (p + nw (l.length + 1))) X s')
    (hA : ∀ cv c ws ty (s' : St σ), d = .ax cv false → cv.levelParams.length < 16777216 → DcN C s.dec cv c ws → XpB s.mem b e cv.type ty → ArgsAt C s'.mem 133143986176 ws → s'.ffi = s.ffi → (∀ q, ¬ (RcS q ∨ D3 q) → s'.mem q = s.mem q) →
      wp (Nm.l_pk_axiom C c ty 133143986176 (nw cv.levelParams.length) 4) (fun _ => Q (p + nw (l.length + 1))) X s')
    (hU : ∀ cv y u c ws ty (s' : St σ), d = .quot cv y → QkOf y u → cv.levelParams.length < 16777216 → DcN C s.dec cv c ws → XpB s.mem b e cv.type ty → ArgsAt C s'.mem 133143986176 ws → s'.ffi = s.ffi → (∀ q, ¬ (RcS q ∨ D3 q) → s'.mem q = s.mem q) →
      wp (Nm.l_pk_axiom C c ty 133143986176 (nw cv.levelParams.length) u) (fun _ => Q (p + nw (l.length + 1))) X s') : wp (Nm.l_fe_rread C p kd) Q X s := by
  have hd : RcC C X RcS p n z s.dec := { h with z0 := h.z0 }
  have h1 : P3 s.dec.mem b e := h0
  have hF : ∀ q, RcS q → RcS q := fun _ h => h
  have fin : ∀ {m : PM σ W}, wp m Q X s.dec → wp ((m.call (fun w => PM.pure (SR.retv w)) PM.throw).retS) Q X s := fun q => wp_retS (wp_call (q.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))
  have u : ∀ {l' d'}, LnAt s.dec.mem p l' (.decl d') → l' = l ∧ d' = d := fun q => by
    obtain ⟨a, c⟩ := lnAt_uniq hl q; exact ⟨a, LineRec.decl.inj c⟩
  dsimp only [Nm.l_fe_rread, Nm.s_fe_rread]
  refine wp_ite (fun _ => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => wp_ite (fun c => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => ?_
  · rw [Fd_r_thm hctx]
    refine fin (fe_r_thm_wp hctx hd hF fun s' l' ps n t v D hv => ?_)
    obtain ⟨rfl, e1⟩ := u D.ln
    exact hT ⟨n, ps, t⟩ v s' e1.symm (e1 ▸ D) hv
  · rw [Fd_r_def hctx]
    refine fin (fe_r_def_wp hctx hd hF fun s' l' ps n t v hh y r f D hv hr => ?_)
    obtain ⟨rfl, e1⟩ := u D.ln
    exact hD ⟨n, ps, t⟩ v hh y r f s' e1.symm (e1 ▸ D) hv hr
  · rw [Fd_r_ind hctx]; exact fin (hI c)
  · rw [Fd_r_opaque hctx]
    refine fin (fe_r_opaque_wp hctx hd hF fun s' l' ps n t v u' D hv => ?_)
    obtain ⟨rfl, e1⟩ := u D.ln
    exact hO ⟨n, ps, t⟩ v u' s' e1.symm (e1 ▸ D) hv
  · rw [Fd_r_axiom hctx]
    refine fin (fe_r_ax3_wp hctx hd hE h1 fun s' l' ps n t c ws ty a q b x g f o => ?_)
    obtain ⟨rfl, e1⟩ := u a
    exact hA ⟨n, ps, t⟩ c ws ty s' e1.symm q b x g f o
  · rw [Fd_r_axiom hctx]
    refine fin (fe_r_qt3_wp hctx hd hE h1 fun s' l' ps n t y q c ws ty a hy z b x g f o => ?_)
    obtain ⟨rfl, e1⟩ := u a
    exact hU ⟨n, ps, t⟩ y q c ws ty s' e1.symm hy z b x g f o
end

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.rread3_wp
