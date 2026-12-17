import ConPanqueque.T.Heap
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Marking and resetting the value heap

`x := Ght` reads the heap top: the continuation runs in the context whose image is the whole current
heap `H₀` (`specR_markI`). `Ght := x` puts the top back at an earlier mark `H₀` that is a prefix of the
context's image (`specR_resetI`): the continuation runs in the context whose image is `H₀`. Nothing in `SR`
other than `HeapEx` mentions the value heap (the memos, caches, stores and environment live in their own
regions, `CtxOK.heapOut`/`heapMemo`/`heapEnv`), so the cells above the mark become free again: the next
allocation adopts them (`HeapAt.words`). The declaration fold resets the heap after each record.
-/

namespace ConPanqueque.T

variable {σ : Type}

/-- `x := Ght; rest`: the continuation sees the current heap as its image, the mark in `x`. -/
theorem specR_markI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (hx : x ∈ D)
    (hk : ∀ H₀ : List (BitVec 64), C.H <+: H₀ →
      SpecR (Inv (ctxH C H₀) s ((x, cellA C H₀.length) :: Γ) M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.assign .local x (.var .global gHt)) rest) s m R := by
  intro t ht
  obtain ⟨H', hp, ha⟩ := ht.sr.heap
  obtain ⟨w0, hw0⟩ := ht.decl x hx
  rw [seq_normal _ (ConsLoop.assign_local t x _ (cellA C H'.length) w0 (by simp [evalHOLExact, ha.top]; rfl) hw0)]
  have ht1 := inv_set ht x (cellA C H'.length)
  have ha1 : HeapAt (setVarHOLFinite x (.val (.word (cellA C H'.length))) t) C.HB C.HN H' :=
    heapAt_frame ha (fun _ _ => rfl) rfl rfl
  exact hk H' hp _ ⟨sr_exactH ht1.sr H' ha1, ht1.env, ht1.mem, ht1.decl⟩

/-- `Ght := x; rest` with `x` a mark `H₀` below the context's image: the continuation sees `H₀` as its
image, and every cell above it is free. -/
theorem specR_resetI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS)
    (H₀ : List (BitVec 64)) (hp₀ : H₀ <+: C.H) (hx : Γ.get x = some (cellA C H₀.length))
    (h : SpecR (Inv (ctxH C H₀) s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.assign .global gHt (.var .local x)) rest) s m R := by
  intro t ht
  obtain ⟨H', hp, ha⟩ := ht.sr.heap
  have hp' : H₀ <+: H' := hp₀.trans hp
  have hl := hp'.length_le
  have htop : t.globals.lookup gHt = some (.val (.word (cellA C H'.length))) := ha.top
  rw [seq_normal _ (assign_ok t .global gHt _ (.val (.word (cellA C H₀.length)))
    (inv_ev ht (e := .var .local x) (v := cellA C H₀.length) (by simp only [sev]; exact hx))
    (by simp [isValidValueHOLFinite, lookupKvarHOLFinite, htop, shapeOfHOLExact, shapeEqHOL]))]
  let t2 := setKvarHOLFinite .global gHt (.val (.word (cellA C H₀.length))) t
  have hgl : ∀ y, y ≠ gHt → t2.globals.lookup y = t.globals.lookup y := fun y hy => by
    simp [t2, setKvarHOLFinite, setGlobalHOLFinite, FUPDATE, Ne.symm hy]
  have hHA : HeapAt t2 C.HB C.HN H₀ := by
    refine ⟨?_, by have := ha.len; omega, ha.lay, fun i hi => ha.dom i hi, fun i hi => ?_,
      fun i hi => ha.words i hi⟩
    · show t2.globals.lookup gHt = some (.val (.word (cellA C H₀.length)))
      simp [t2, setKvarHOLFinite, setGlobalHOLFinite, FUPDATE]
    · show t.memory _ = _
      rw [ha.val i (by omega), List.IsPrefix.getElem hp' hi]
  have hsr := ht.sr
  refine h t2 ⟨⟨srep_frame hsr.rep ⟨rfl, rfl, rfl, rfl⟩ rfl (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
      by rw [hgl _ (by decide)]; exact hsr.gdir, by rw [hgl _ (by decide)]; exact hsr.gfln,
      by rw [hgl _ (by decide)]; exact hsr.gfll, by rw [hgl _ (by decide)]; exact hsr.gfls,
      by rw [hgl _ (by decide)]; exact hsr.gfle, by rw [hgl _ (by decide)]; exact hsr.gkb, hsr.code,
      hsr.kbuf, fun k => memoAtE_of_eq (hsr.memo k) rfl rfl,
      fun k => memoAtNE_frame (hsr.memoN k) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
      fun k => cacheAt_frame (hsr.cache k) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
      modeAt_frame hsr.mode (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl (hgl _ (by decide)),
      envAt_frame hsr.env (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl
        ⟨hgl _ (by decide), hgl _ (by decide)⟩, hsr.pins, ⟨H₀, List.prefix_refl _, hHA⟩, hsr.twf, hsr.envd,
      hsr.floor, hsr.cok⟩, ht.env, ht.mem, ht.decl⟩

end ConPanqueque.T
