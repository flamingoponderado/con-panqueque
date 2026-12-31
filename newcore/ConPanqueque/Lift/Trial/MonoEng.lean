import ConPanqueque.Lift.Trial.MonoRed

/-!
# Trial: more fuel changes no answer, inference and conversion of the model
-/

namespace ConPanqueque.Lift.Mono
open ConLeche NM.L2

structure WArgUp (g g' : WArg) : Prop where
  ty : g.ty ≼ g'.ty
  val : g.val ≼ g'.val
  val0 : g.val0 ≼ g'.val0

theorem substGo_step (σ : List (Nat × Nat)) (lmin : Nat) : ∀ k, (∀ v mm s, substGo σ lmin k v mm s ≼ substGo σ lmin (k + 1) v mm s) ∧
    ∀ l mm s, substGos σ lmin k l mm s ≼ substGos σ lmin (k + 1) l mm s := by
  intro k
  induction k with
  | zero => exact ⟨fun v mm s => by rw [substGo]; exact .inl rfl, fun l mm s => by cases l <;> (simp only [substGos]; first | exact Up.refl _ | exact .inl rfl)⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun v mm s => ?_, fun l mm s => ?_⟩
    · rw [substGo, substGo]; dsimp only; up [h1, h2]
    · cases l with
      | nil => simp only [substGos]; exact Up.refl _
      | cons a l => rw [substGos, substGos]; dsimp only; up [h1, h2]

theorem substm_up (σ : List (Nat × Nat)) {k k' : Nat} (hk : k ≤ k') (v : Nat) (s : State) : substm σ k v s ≼ substm σ k' v s := by
  unfold substm
  dsimp only
  split
  · exact Up.refl _
  · rcases of_step (f := fun k => substGo σ (σ.foldl (fun m p => min m p.1) (2 ^ 32 - 1)) k v [] s) (fun k => (substGo_step σ _ k).1 v [] s) hk with q | q
    · rw [q]; exact .inl rfl
    · rw [q]; exact Up.refl _
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply substm_up)

theorem substFr_up (σ : List (Nat × Nat)) {k k' : Nat} (hk : k ≤ k') (v : Nat) (s : State) : substFr σ k v s ≼ substFr σ k' v s := by
  unfold substFr
  split
  · exact Up.refl _
  · rename_i fr _
    rcases of_step (f := fun k => substGos σ (σ.foldl (fun m p => min m p.1) (2 ^ 32 - 1)) k fr.slots [] s) (fun k => (substGo_step σ _ k).2 fr.slots [] s) hk with q | q
    · rw [q]; exact .inl rfl
    · rw [q]; exact Up.refl _
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply substFr_up)

theorem onPi_up (r : VRec) {y y' : Nat → Nat → K Bool} (h : ∀ a b, y a b ≼ y' a b) : onPi r y ≼ onPi r y' := by
  unfold onPi; up [h]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply onPi_up)

theorem onPiN_up (r : Option NRec) {y y' : Nat → Nat → K Bool} (h : ∀ a b, y a b ≼ y' a b) : onPiN r y ≼ onPiN r y' := by
  unfold onPiN; up [h]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply onPiN_up)

theorem ensureSortT2_up {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) :
    ∀ y0, ensureSortT2 wh2 y0 ≼ ensureSortT2 wh2' y0 := by
  intro y0
  unfold ensureSortT2; up [hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ensureSortT2_up)

theorem inferPi2_up (ops : AtomOps) (lo : LvlOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) (dn : Nat) (bn : Nat) (f : Nat) :
    inferPi2 ops lo k wh2 inf2 dn bn f  ≼ inferPi2 ops lo k' wh2' inf2' dn bn f  := by
  unfold inferPi2; up [hwh2, hinf2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferPi2_up)

theorem inferLam2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) (n : Nat) (dn : Nat) (bn : Nat) (f : Nat) :
    inferLam2 ops k wh2 inf2 n dn bn f  ≼ inferLam2 ops k' wh2' inf2' n dn bn f  := by
  unfold inferLam2; up [hwh2, hinf2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferLam2_up)

theorem inferLet2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) (tn : Nat) (vn : Nat) (bn : Nat) (f : Nat) :
    inferLet2 ops k wh2 inf2 chk2 tn vn bn f  ≼ inferLet2 ops k' wh2' inf2' chk2' tn vn bn f  := by
  unfold inferLet2; up [hwh2, hinf2, hchk2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferLet2_up)

theorem dropP2_up {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) (v : Nat) :
    dropP2 infp2 v  ≼ dropP2 infp2' v  := by
  unfold dropP2; up [hinfp2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply dropP2_up)

theorem andThen2_up {r r' : K Bool} (hr : r ≼ r') {k k' : K Bool} (hk : k ≼ k') :
    andThen2 r k  ≼ andThen2 r' k'  := by
  unfold andThen2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply andThen2_up)

theorem orElse2_up {r r' : K Bool} (hr : r ≼ r') {k k' : K Bool} (hk : k ≼ k') :
    orElse2 r k  ≼ orElse2 r' k'  := by
  unfold orElse2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply orElse2_up)

theorem idChk2_up {rec2 rec2' : T2 → Nat → K Bool} (hrec2 : ∀ x0 x1, rec2 x0 x1 ≼ rec2' x0 x1) (Tb : T2) (c : Nat) :
    idChk2 rec2 Tb c  ≼ idChk2 rec2' Tb c  := by
  unfold idChk2; up [hrec2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply idChk2_up)

theorem idConv2_up {cv2 cv2' : Nat → Nat → K Bool} (hcv2 : ∀ x0 x1, cv2 x0 x1 ≼ cv2' x0 x1) (a : Nat) (b : Nat) :
    idConv2 cv2 a b  ≼ idConv2 cv2' a b  := by
  unfold idConv2; up [hcv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply idConv2_up)

theorem checkLamW2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → K Bool} (hcv2 : ∀ x0 x1, cv2 x0 x1 ≼ cv2' x0 x1) {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) {rec2 rec2' : T2 → Nat → K Bool} (hrec2 : ∀ x0 x1, rec2 x0 x1 ≼ rec2' x0 x1) (n : Nat) (dn : Nat) (bn : Nat) (f : Nat) (w : Nat) :
    checkLamW2 ops k cv2 inf2 rec2 n dn bn f w  ≼ checkLamW2 ops k' cv2' inf2' rec2' n dn bn f w  := by
  unfold checkLamW2; up [hcv2, hinf2, hrec2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply checkLamW2_up)

theorem checkT2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {cv2 cv2' : Nat → Nat → K Bool} (hcv2 : ∀ x0 x1, cv2 x0 x1 ≼ cv2' x0 x1) {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) {rec2 rec2' : T2 → Nat → K Bool} (hrec2 : ∀ x0 x1, rec2 x0 x1 ≼ rec2' x0 x1) (T : T2) (A : Nat) :
    checkT2 ops k wh2 cv2 inf2 rec2 T A  ≼ checkT2 ops k' wh2' cv2' inf2' rec2' T A  := by
  unfold checkT2; up [hwh2, hcv2, hinf2, hrec2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply checkT2_up)

theorem checkArg2_up {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) {g g' : WArg} (hg : WArgUp g g') (Ta : T2) (d : Nat) :
    checkArg2 chk2 g Ta d  ≼ checkArg2 chk2' g' Ta d  := by
  unfold checkArg2; up [hchk2, hg.ty, hg.val, hg.val0]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply checkArg2_up)

theorem evalN_step (ops : AtomOps) (wr : Bool) : ∀ k n src P s, evalN ops wr k n src P s ≼ evalN ops wr (k + 1) n src P s := by
  intro k
  induction k with
  | zero => intro n src P s; rw [evalN]; exact .inl rfl
  | succ k ih => intro n src P s; rw [evalN, evalN]; dsimp only; up [ih]

theorem evalN_up (ops : AtomOps) (wr : Bool) {k k' : Nat} (hk : k ≤ k') (n src : Nat) (P : List Nat) (s : State) :
    evalN ops wr k n src P s ≼ evalN ops wr k' n src P s :=
  of_step (f := fun k => evalN ops wr k n src P s) (fun k => evalN_step ops wr k n src P s) hk
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply evalN_up)

theorem walkPi2_up {γ : Type} (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) {g g' : WArg} (hg : WArgUp g g') (w : Nat) {cont cont' : T2 → Pend2 → K γ} (hcont : ∀ x0 x1, cont x0 x1 ≼ cont' x0 x1) :
    walkPi2 ops k chk2 g w cont  ≼ walkPi2 ops k' chk2' g' w cont'  := by
  unfold walkPi2; up [hchk2, hg.ty, hg.val, hg.val0, hcont]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply walkPi2_up)

theorem walkVal2_up {γ : Type} (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) {g g' : WArg} (hg : WArgUp g g') (t : Nat) {cont cont' : T2 → Pend2 → K γ} (hcont : ∀ x0 x1, cont x0 x1 ≼ cont' x0 x1) :
    walkVal2 ops k wh2 chk2 g t cont  ≼ walkVal2 ops k' wh2' chk2' g' t cont'  := by
  unfold walkVal2; up [hwh2, hchk2, hg.ty, hg.val, hg.val0, hcont]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply walkVal2_up)

theorem walkLam2_up {γ : Type} (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) {g g' : WArg} (hg : WArgUp g g') (n : Nat) (f : Nat) (og : Pend2) {cont cont' : T2 → Pend2 → K γ} (hcont : ∀ x0 x1, cont x0 x1 ≼ cont' x0 x1) :
    walkLam2 ops k inf2 chk2 g n f og cont  ≼ walkLam2 ops k' inf2' chk2' g' n f og cont'  := by
  unfold walkLam2; up [hinf2, hchk2, hg.ty, hg.val, hg.val0, hcont]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply walkLam2_up)

theorem dropN2_up {f f' : Nat → Nat → K (T2 × Pend2)} (h : ∀ a b, f a b ≼ f' a b) (n e : Nat) : dropN2 f n e ≼ dropN2 f' n e := by
  unfold dropN2; up [h]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply dropN2_up)

theorem walkP2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ v, wh2 v ≼ wh2' v) {inf2 inf2' : Nat → Nat → K T2}
    (hinf2 : ∀ a b, inf2 a b ≼ inf2' a b) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ a b, chk2 a b ≼ chk2' a b) {g g' : Nat → WArg}
    (hg : ∀ a, WArgUp (g a) (g' a)) : ∀ (l : List Nat) (T : T2) (og : Pend2),
    walkP2 ops k wh2 inf2 chk2 T og (l.map g) ≼ walkP2 ops k' wh2' inf2' chk2' T og (l.map g') := by
  intro l
  induction l with
  | nil => intro T og; simp only [List.map_nil, walkP2]; exact Up.refl _
  | cons a l ih =>
    intro T og
    cases T with
    | val t => simp only [List.map_cons, walkP2]; up [hg, ih, hwh2, hinf2, hchk2]
    | lamTy n f => simp only [List.map_cons, walkP2]; up [hg, ih, hwh2, hinf2, hchk2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply walkP2_up)

theorem telArg2_up {γ : Type} (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) (pn pf : Nat) (P : List Nat) {g g' : WArg} (hg : WArgUp g g') (last : Bool) {cont cont' : WSt → K γ} (hcont : ∀ S, cont S ≼ cont' S) :
    telArg2 ops k chk2 pn pf P g last cont  ≼ telArg2 ops k' chk2' pn pf P g' last cont'  := by
  unfold telArg2; up [hchk2, hg.ty, hg.val, hg.val0, hcont]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply telArg2_up)

theorem walkT2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ v, wh2 v ≼ wh2' v) {inf2 inf2' : Nat → Nat → K T2}
    (hinf2 : ∀ a b, inf2 a b ≼ inf2' a b) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ a b, chk2 a b ≼ chk2' a b) {g g' : Nat → WArg}
    (hg : ∀ a, WArgUp (g a) (g' a)) : ∀ (l : List Nat) (S : WSt), walkT2 ops k wh2 inf2 chk2 (l.map g) S ≼ walkT2 ops k' wh2' inf2' chk2' (l.map g') S := by
  intro l
  induction l with
  | nil => intro S; cases S <;> (simp only [List.map_nil, walkT2]; exact Up.refl _)
  | cons a l ih =>
    intro S
    have e : (l.map g).isEmpty = (l.map g').isEmpty := by cases l <;> rfl
    cases S with
    | tel pn pf P => simp only [List.map_cons, walkT2, e]; up [hg, ih]
    | ty T og =>
      cases T with
      | val t => simp only [List.map_cons, walkT2, e]; up [hg, ih, hwh2, hinf2, hchk2]
      | lamTy n f => simp only [List.map_cons, walkT2]; up [hg, ih, hwh2, hinf2, hchk2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply walkT2_up)

theorem nodeArg_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {inf2 inf2' : Nat → Nat → K T2} (hinf2 : ∀ a b, inf2 a b ≼ inf2' a b) (fe a : Nat) :
    WArgUp (nodeArg ops k inf2 fe a) (nodeArg ops k' inf2' fe a) := by
  unfold nodeArg
  exact ⟨hinf2 _ _, by dsimp only; up, Up.refl _⟩
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply nodeArg_up)

theorem valArg_up {infp2 infp2' : Nat → K (T2 × Pend2)} (h : ∀ a, infp2 a ≼ infp2' a) (a : Nat) : WArgUp (valArg infp2 a) (valArg infp2' a) := by
  unfold valArg
  exact ⟨by dsimp only; up [h], Up.refl _, Up.refl _⟩
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply valArg_up)

theorem inferApp2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infn2 infn2' : Nat → Nat → K (T2 × Pend2)} (hinfn2 : ∀ x0 x1, infn2 x0 x1 ≼ infn2' x0 x1) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) (n : Nat) (f : Nat) :
    inferApp2 ops k wh2 infn2 chk2 n f  ≼ inferApp2 ops k' wh2' infn2' chk2' n f  := by
  unfold inferApp2; up [hwh2, hinfn2, hchk2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferApp2_up)

theorem noOg2_up {c c' : K T2} (hc : c ≼ c') :
    noOg2 c  ≼ noOg2 c'  := by
  unfold noOg2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply noOg2_up)

theorem nodeStep2_up (ops : AtomOps) (lo : LvlOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infn2 infn2' : Nat → Nat → K (T2 × Pend2)} (hinfn2 : ∀ x0 x1, infn2 x0 x1 ≼ infn2' x0 x1) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) {proj2 proj2' : Nat → Nat → K (T2 × Pend2)} (hproj2 : ∀ x0 x1, proj2 x0 x1 ≼ proj2' x0 x1) (n : Nat) (f : Nat) :
    nodeStep2 ops lo k wh2 infn2 chk2 proj2 n f  ≼ nodeStep2 ops lo k' wh2' infn2' chk2' proj2' n f  := by
  unfold nodeStep2; up [hwh2, hinfn2, hchk2, hproj2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply nodeStep2_up)

theorem appV2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {infn2 infn2' : Nat → Nat → K (T2 × Pend2)} (hinfn2 : ∀ x0 x1, infn2 x0 x1 ≼ infn2' x0 x1) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) (v : Nat) :
    appV2 ops k wh2 infp2 infn2 chk2 v  ≼ appV2 ops k' wh2' infp2' infn2' chk2' v  := by
  unfold appV2; up [hwh2, hinfp2, hinfn2, hchk2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply appV2_up)

theorem rowOk2_up (cmp : LvlCmp) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infv2 infv2' : Nat → K Nat} (hinfv2 : ∀ x0, infv2 x0 ≼ infv2' x0) (gs : Nat) (d : Nat) :
    rowOk2 cmp wh2 infv2 gs d  ≼ rowOk2 cmp wh2' infv2' gs d  := by
  unfold rowOk2; up [hwh2, hinfv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply rowOk2_up)

theorem rowsOk2_up (cmp : LvlCmp) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infv2 infv2' : Nat → K Nat} (hinfv2 : ∀ x0, infv2 x0 ≼ infv2' x0) (gs : Nat) :
    ∀ y0, rowsOk2 cmp wh2 infv2 gs y0 ≼ rowsOk2 cmp wh2' infv2' gs y0 := by
  intro y0
  induction y0 with
  | nil => (simp only [rowsOk2]; up [hwh2, hinfv2])
  | cons a l ih => (simp only [rowsOk2]; up [hwh2, hinfv2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply rowsOk2_up)

theorem openParams2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') :
    ∀ y0 y1 y2, openParams2 ops k y0 y1 y2 ≼ openParams2 ops k' y0 y1 y2 := by
  intro y0 y1 y2
  induction y0 generalizing y1 y2 with
  | zero => (simp only [openParams2]; up)
  | succ m ih => (simp only [openParams2]; up [ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply openParams2_up)

theorem guardRows2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') :
    ∀ y0 y1 y2, guardRows2 ops k y0 y1 y2 ≼ guardRows2 ops k' y0 y1 y2 := by
  intro y0 y1 y2
  induction y0 generalizing y1 y2 with
  | zero => (simp only [guardRows2]; up)
  | succ m ih => (simp only [guardRows2]; up [ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply guardRows2_up)

theorem guardRowsTop2_up (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infv2 infv2' : Nat → K Nat} (hinfv2 : ∀ x0, infv2 x0 ≼ infv2' x0) (t : Nat) (ls : Nat) (i : Nat) (gs : Nat) :
    guardRowsTop2 ops io cmp k wh2 infv2 t ls i gs  ≼ guardRowsTop2 ops io cmp k' wh2' infv2' t ls i gs  := by
  unfold guardRowsTop2; up [hwh2, hinfv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply guardRowsTop2_up)

theorem guardTail2_up (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infv2 infv2' : Nat → K Nat} (hinfv2 : ∀ x0, infv2 x0 ≼ infv2' x0) (t : Nat) (ls : Nat) (i : Nat) (gs : Nat) :
    guardTail2 ops io cmp k wh2 infv2 t ls i gs  ≼ guardTail2 ops io cmp k' wh2' infv2' t ls i gs  := by
  unfold guardTail2; up [hwh2, hinfv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply guardTail2_up)

theorem guard2_up (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infv2 infv2' : Nat → K Nat} (hinfv2 : ∀ x0, infv2 x0 ≼ infv2' x0) (t : Nat) (ls : Nat) (i : Nat) :
    guard2 ops io cmp k wh2 infv2 t ls i  ≼ guard2 ops io cmp k' wh2' infv2' t ls i  := by
  unfold guard2; up [hwh2, hinfv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply guard2_up)

theorem once2_up (v : Nat) (i : Nat) {c c' : K Bool} (hc : c ≼ c') : once2 v i c ≼ once2 v i c' := by
  unfold once2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply once2_up)

theorem guardMemo2_up (v : Nat) (i : Nat) {c c' : K Bool} (hc : c ≼ c') : guardMemo2 v i c ≼ guardMemo2 v i c' := once2_up v (i + 1) hc
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply guardMemo2_up)

theorem unitMemo2_up (v : Nat) {c c' : K Bool} (hc : c ≼ c') : unitMemo2 v c ≼ unitMemo2 v c' := once2_up v 0 hc
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply unitMemo2_up)

theorem projType2_up {γ : Type} (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') {g2 g2' : Nat → Nat → Nat → K Bool} (hg2 : ∀ x0 x1 x2, g2 x0 x1 x2 ≼ g2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {fin2 fin2' : Nat → K γ} (hfin2 : ∀ x0, fin2 x0 ≼ fin2' x0) (sn : Nat) (i : Nat) (tp : Nat) (subj : Nat) :
    projType2 ops io k g2 wh2 fin2 sn i tp subj  ≼ projType2 ops io k' g2' wh2' fin2' sn i tp subj  := by
  unfold projType2; up [hg2, hwh2, hfin2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply projType2_up)

theorem ioProj2_up (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') {g2 g2' : Nat → Nat → Nat → K Bool} (hg2 : ∀ x0 x1 x2, g2 x0 x1 x2 ≼ g2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infn2 infn2' : Nat → Nat → K Nat} (hinfn2 : ∀ x0 x1, infn2 x0 x1 ≼ infn2' x0 x1) (n : Nat) (f : Nat) :
    ioProj2 ops io k g2 wh2 infn2 n f  ≼ ioProj2 ops io k' g2' wh2' infn2' n f  := by
  unfold ioProj2; up [hg2, hwh2, hinfn2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ioProj2_up)

theorem projN2_up (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') {g2 g2' : Nat → Nat → Nat → K Bool} (hg2 : ∀ x0 x1 x2, g2 x0 x1 x2 ≼ g2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infn2 infn2' : Nat → Nat → K (T2 × Pend2)} (hinfn2 : ∀ x0 x1, infn2 x0 x1 ≼ infn2' x0 x1) (n : Nat) (f : Nat) :
    projN2 ops io k g2 wh2 infn2 n f  ≼ projN2 ops io k' g2' wh2' infn2' n f  := by
  unfold projN2; up [hg2, hwh2, hinfn2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply projN2_up)

theorem constTy2_up (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') (c : Nat) (ls : Nat) :
    constTy2 ops io k c ls  ≼ constTy2 ops io k' c ls  := by
  unfold constTy2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply constTy2_up)

theorem inferAtom2_up (ops : AtomOps) (io : InstOps) (lo : LvlOps) {k k' : Nat} (hk : k ≤ k') :
    ∀ y0, inferAtom2 ops io lo k y0 ≼ inferAtom2 ops io lo k' y0 := by
  intro y0
  unfold inferAtom2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferAtom2_up)

theorem snapsThen_up {α : Type} {f f' : K α} (h : f ≼ f') : ∀ j, snapsThen j f ≼ snapsThen j f'
  | 0 => h
  | j + 1 => by have ih := snapsThen_up h j; rw [snapsThen, snapsThen]; up [ih]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply snapsThen_up)

theorem walkGo_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) :
    ∀ m y0 y1, walkGo ops k wh2 m y0 y1 ≼ walkGo ops k' wh2' m y0 y1 := by
  intro m
  induction m with
  | zero => intro y0 y1; exact Up.refl _
  | succ m ih =>
    intro y0 y1
    cases y1 with
    | nil => exact Up.refl _
    | cons a l => rw [walkGo, walkGo]; up [hwh2, ih]

theorem walkIO2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) :
    ∀ y0 y1, walkIO2 ops k wh2 y0 y1 ≼ walkIO2 ops k' wh2' y0 y1 := fun y0 y1 => walkGo_up ops hk hwh2 y1.length y0 y1
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply walkIO2_up)

theorem ioStep2_up (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (v : Nat) :
    ioStep2 ops io lo cmp k wc2 wh2 infio2 v  ≼ ioStep2 ops io lo cmp k' wc2' wh2' infio2' v  := by
  unfold ioStep2; up [hwc2, hwh2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ioStep2_up)

theorem ioVal2_up (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (v : Nat) :
    ioVal2 ops io lo cmp k wc2 wh2 infio2 v  ≼ ioVal2 ops io lo cmp k' wc2' wh2' infio2' v  := by
  unfold ioVal2; up [hwc2, hwh2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ioVal2_up)

theorem valP2_up (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {appV appV' : Nat → K (T2 × Pend2)} (happV : ∀ x0, appV x0 ≼ appV' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (v : Nat) :
    valP2 ops io lo cmp k appV wh2 infp2 infio2 v  ≼ valP2 ops io lo cmp k' appV' wh2' infp2' infio2' v  := by
  unfold valP2; up [happV, hwh2, hinfp2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply valP2_up)

theorem inferPiIO2_up (ops : AtomOps) (lo : LvlOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {inf2 inf2' : Nat → Nat → K Nat} (hinf2 : ∀ x0 x1, inf2 x0 x1 ≼ inf2' x0 x1) (dn : Nat) (bn : Nat) (f : Nat) :
    inferPiIO2 ops lo k wh2 inf2 dn bn f  ≼ inferPiIO2 ops lo k' wh2' inf2' dn bn f  := by
  unfold inferPiIO2; up [hwh2, hinf2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferPiIO2_up)

theorem nodeStepIO2_up (ops : AtomOps) (lo : LvlOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infn2 infn2' : Nat → Nat → K Nat} (hinfn2 : ∀ x0 x1, infn2 x0 x1 ≼ infn2' x0 x1) {proj2 proj2' : Nat → Nat → K Nat} (hproj2 : ∀ x0 x1, proj2 x0 x1 ≼ proj2' x0 x1) (n : Nat) (f : Nat) :
    nodeStepIO2 ops lo k wh2 infn2 proj2 n f  ≼ nodeStepIO2 ops lo k' wh2' infn2' proj2' n f  := by
  unfold nodeStepIO2; up [hwh2, hinfn2, hproj2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply nodeStepIO2_up)

theorem inferNode2_up (ops : AtomOps) (lf : Leaf2) {k k' : Nat} (hk : k ≤ k') {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {step2 step2' : Nat → Nat → K (T2 × Pend2)} (hstep2 : ∀ x0 x1, step2 x0 x1 ≼ step2' x0 x1) (n : Nat) (fe : Nat) :
    inferNode2 ops lf k infp2 step2 n fe  ≼ inferNode2 ops lf k' infp2' step2' n fe  := by
  unfold inferNode2; up [hinfp2, hstep2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferNode2_up)

theorem inferIONode2_up (ops : AtomOps) (lf : Leaf2) {k k' : Nat} (hk : k ≤ k') {infv2 infv2' : Nat → K Nat} (hinfv2 : ∀ x0, infv2 x0 ≼ infv2' x0) {step2 step2' : Nat → Nat → K Nat} (hstep2 : ∀ x0 x1, step2 x0 x1 ≼ step2' x0 x1) (n : Nat) (fe : Nat) :
    inferIONode2 ops lf k infv2 step2 n fe  ≼ inferIONode2 ops lf k' infv2' step2' n fe  := by
  unfold inferIONode2; up [hinfv2, hstep2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply inferIONode2_up)

theorem propType2_up (cmp : LvlCmp) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) (t : Nat) :
    propType2 cmp wh2 infp2 t  ≼ propType2 cmp wh2' infp2' t  := by
  unfold propType2; up [hwh2, hinfp2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply propType2_up)

theorem isProofFull2_up (cmp : LvlCmp) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) (v : Nat) :
    isProofFull2 cmp wh2 infp2 v  ≼ isProofFull2 cmp wh2' infp2' v  := by
  unfold isProofFull2; up [hwh2, hinfp2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply isProofFull2_up)

theorem isProofFilter2_up (cmp : LvlCmp) {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (v : Nat) :
    isProofFilter2 cmp wc2 wh2 infio2 v  ≼ isProofFilter2 cmp wc2' wh2' infio2' v  := by
  unfold isProofFilter2; up [hwc2, hwh2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply isProofFilter2_up)

theorem isProof2_up {rd2 rd2' : Nat → K (Option Bool)} (hrd2 : ∀ x0, rd2 x0 ≼ rd2' x0) (cmp : LvlCmp) {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (v : Nat) :
    isProof2 rd2 cmp wc2 wh2 infp2 infio2 v  ≼ isProof2 rd2' cmp wc2' wh2' infp2' infio2' v  := by
  unfold isProof2; up [hrd2, hwc2, hwh2, hinfp2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply isProof2_up)

theorem convArgs2_up {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) :
    ∀ y0 y1, convArgs2 cv2 y0 y1 ≼ convArgs2 cv2' y0 y1 := by
  intro y0 y1
  induction y0 generalizing y1 with
  | nil => cases y1 <;> (simp only [convArgs2]; up [hcv2])
  | cons a l ih => cases y1 <;> (simp only [convArgs2]; up [hcv2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply convArgs2_up)

theorem unitFields2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {ul2 ul2' : Nat → K Bool} (hul2 : ∀ x0, ul2 x0 ≼ ul2' x0) :
    ∀ y0 y1, unitFields2 ops k ul2 y0 y1 ≼ unitFields2 ops k' ul2' y0 y1 := by
  intro y0 y1
  induction y0 generalizing y1 with
  | zero => (simp only [unitFields2]; up [hul2])
  | succ m ih => (simp only [unitFields2]; up [hul2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply unitFields2_up)

theorem unitLike2_up (io : InstOps) (ops : AtomOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) :
    ∀ y0 y1, unitLike2 io ops cmp k wh2 infp2 y0 y1 ≼ unitLike2 io ops cmp k' wh2' infp2' y0 y1 := by
  intro y0 y1
  induction y0 generalizing y1 with
  | zero => (simp only [unitLike2]; up [hwh2, hinfp2])
  | succ m ih => (simp only [unitLike2]; up [hwh2, hinfp2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply unitLike2_up)

theorem unitRule2_up {ul2 ul2' : Nat → K Bool} (hul2 : ∀ x0, ul2 x0 ≼ ul2' x0) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (a : Nat) (b : Nat) :
    ∀ y0, unitRule2 ul2 infp2 chk2 infio2 a b y0 ≼ unitRule2 ul2' infp2' chk2' infio2' a b y0 := by
  intro y0
  unfold unitRule2; up [hul2, hinfp2, hchk2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply unitRule2_up)

theorem etaArgs2_up {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ a b A, cv2 a b A ≼ cv2' a b A) (T b : Nat) :
    ∀ (n j : Nat) (l : List Nat), etaArgs2 cv2 T b j n l ≼ etaArgs2 cv2' T b j n l := by
  intro n
  induction n with
  | zero => intro j l; cases l <;> (simp only [etaArgs2]; exact Up.refl _)
  | succ n ih =>
    intro j l
    cases l with
    | nil => simp only [etaArgs2]; exact Up.refl _
    | cons a l => simp only [etaArgs2]; up [hcv2, ih]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply etaArgs2_up)

theorem seta2_up (cmp : LvlCmp) {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (a : Nat) (b : Nat) :
    seta2 cmp cv2 wh2 infio2 a b  ≼ seta2 cmp cv2' wh2' infio2' a b  := by
  unfold seta2; up [hcv2, hwh2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply seta2_up)

theorem pairEq2_up {inf2 inf2' : Nat → K T2} (hinf2 : ∀ x0, inf2 x0 ≼ inf2' x0) {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) (p : Nat) (q : Nat) :
    pairEq2 inf2 isp2 cu2 p q  ≼ pairEq2 inf2' isp2' cu2' p q  := by
  unfold pairEq2; up [hinf2, hisp2, hcu2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply pairEq2_up)

theorem entriesEq2_up {inf2 inf2' : Nat → K T2} (hinf2 : ∀ x0, inf2 x0 ≼ inf2' x0) {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) :
    ∀ y0 y1, entriesEq2 inf2 isp2 cu2 y0 y1 ≼ entriesEq2 inf2' isp2' cu2' y0 y1 := by
  intro y0 y1
  induction y0 generalizing y1 with
  | nil => cases y1 <;> (simp only [entriesEq2]; up [hinf2, hisp2, hcu2])
  | cons a l ih => cases y1 <;> (simp only [entriesEq2]; up [hinf2, hisp2, hcu2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply entriesEq2_up)

theorem loop2_up {inf2 inf2' : Nat → K T2} (hinf2 : ∀ x0, inf2 x0 ≼ inf2' x0) {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) (a : Nat) (b : Nat) (o : Option (List Nat × List Nat)) :
    loop2 inf2 isp2 cu2 a b o  ≼ loop2 inf2' isp2' cu2' a b o  := by
  unfold loop2; up [hinf2, hisp2, hcu2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply loop2_up)

theorem same2_up {inf2 inf2' : Nat → K T2} (hinf2 : ∀ x0, inf2 x0 ≼ inf2' x0) {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) (a : Nat) (b : Nat) :
    same2 inf2 isp2 cu2 a b  ≼ same2 inf2' isp2' cu2' a b  := by
  unfold same2; up [hinf2, hisp2, hcu2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply same2_up)

theorem spineT2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) :
    ∀ y0 y1 y2, spineT2 ops k cv2 wh2 y0 y1 y2 ≼ spineT2 ops k' cv2' wh2' y0 y1 y2 := by
  intro y0 y1 y2
  induction y1 generalizing y0 y2 with
  | nil => cases y2 <;> (simp only [spineT2]; up [hcv2, hwh2])
  | cons a l ih => cases y2 <;> (simp only [spineT2]; up [hcv2, hwh2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply spineT2_up)

theorem headTy2_up {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {infio2 infio2' : Nat → K Nat} (hinfio2 : ∀ x0, infio2 x0 ≼ infio2' x0) (h : Nat) :
    headTy2 infp2 infio2 h  ≼ headTy2 infp2' infio2' h  := by
  unfold headTy2; up [hinfp2, hinfio2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply headTy2_up)

theorem headOk2_up (cmp : LvlCmp) {pj2 pj2' : Nat → Nat → Nat → Nat → K Bool} (hpj2 : ∀ sn i a b, pj2 sn i a b ≼ pj2' sn i a b) (a : Nat) (b : Nat) :
    headOk2 cmp pj2 a b ≼ headOk2 cmp pj2' a b := by
  unfold headOk2; up [hpj2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply headOk2_up)

theorem first2_up {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) (as bs : List Nat) : first2 cv2 as bs ≼ first2 cv2' as bs := by
  unfold first2; up [hcv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply first2_up)

theorem spArg2_up {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {dom dom' : K Nat} (hd : dom ≼ dom') (a b : Nat) :
    spArg2 cv2 dom a b ≼ spArg2 cv2' dom' a b := by
  unfold spArg2; up [hcv2, hd]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply spArg2_up)

theorem spTel2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) (pn pf : Nat) (P : List Nat) (a b : Nat)
    {c c' : SpSt → K Bool} (hc : ∀ S, c S ≼ c' S) : spTel2 ops k cv2 pn pf P a b c ≼ spTel2 ops k' cv2' pn pf P a b c' := by
  unfold spTel2; up [hcv2, hc]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply spTel2_up)

theorem spTy2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0)
    (t a b : Nat) (as bs : List Nat) {c c' : SpSt → K Bool} (hc : ∀ S, c S ≼ c' S) : spTy2 ops k cv2 wh2 t a b as bs c ≼ spTy2 ops k' cv2' wh2' t a b as bs c' := by
  unfold spTy2; up [hcv2, hwh2, hc]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply spTy2_up)

theorem spineP2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) :
    ∀ as bs S, spineP2 ops k cv2 wh2 as bs S ≼ spineP2 ops k' cv2' wh2' as bs S := by
  intro as
  induction as with
  | nil => intro bs S; cases bs <;> (simp only [spineP2]; up [hcv2, hwh2])
  | cons a l ih => intro bs S; cases bs <;> cases S <;> (simp only [spineP2]; up [hcv2, hwh2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply spineP2_up)

theorem appRuleP2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {hd2 hd2' : Nat → Nat → K Bool} (hhd2 : ∀ x0 x1, hd2 x0 x1 ≼ hd2' x0 x1) {hty2 hty2' : Nat → K (Option Nat)} (hhty2 : ∀ x0, hty2 x0 ≼ hty2' x0) {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (a : Nat) (b : Nat) :
    appRuleP2 ops k hd2 hty2 cv2 wh2 a b  ≼ appRuleP2 ops k' hd2' hty2' cv2' wh2' a b  := by
  unfold appRuleP2; up [hhd2, hhty2, hcv2, hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply appRuleP2_up)

theorem convPi2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) (a : Nat) (b : Nat) :
    convPi2 ops k cv2 a b  ≼ convPi2 ops k' cv2' a b  := by
  unfold convPi2; up [hcv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply convPi2_up)

theorem extRule2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {ap2 ap2' : Nat → List Nat → K Nat} (hap2 : ∀ x0 x1, ap2 x0 x1 ≼ ap2' x0 x1) (a : Nat) (b : Nat) (t : Nat) :
    extRule2 ops k cv2 wh2 ap2 a b t  ≼ extRule2 ops k' cv2' wh2' ap2' a b t  := by
  unfold extRule2; up [hcv2, hwh2, hap2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply extRule2_up)

theorem lamRule2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {ap2 ap2' : Nat → List Nat → K Nat} (hap2 : ∀ x0 x1, ap2 x0 x1 ≼ ap2' x0 x1) (a : Nat) (b : Nat) :
    ∀ y0, lamRule2 ops k cv2 cu2 wh2 ap2 a b y0 ≼ lamRule2 ops k' cv2' cu2' wh2' ap2' a b y0 := by
  intro y0
  unfold lamRule2; up [hcv2, hcu2, hwh2, hap2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply lamRule2_up)

theorem natRule2_up (lo : LitOps) {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) (a : Nat) (b : Nat) :
    natRule2 lo cv2 a b  ≼ natRule2 lo cv2' a b  := by
  unfold natRule2; up [hcv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply natRule2_up)

theorem natClosed2_up {lit2 lit2' : Nat → K (Option Nat)} (hlit2 : ∀ x0, lit2 x0 ≼ lit2' x0) (v : Nat) (other : Nat) :
    natClosed2 lit2 v other  ≼ natClosed2 lit2' v other  := by
  unfold natClosed2; up [hlit2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply natClosed2_up)

theorem lazyRest2_up {natRule2 natRule2' : Nat → Nat → K (Option Bool)} (hnatRule2 : ∀ x0 x1, natRule2 x0 x1 ≼ natRule2' x0 x1) {nat2 nat2' : Nat → Nat → K (Option Nat)} (hnat2 : ∀ x0 x1, nat2 x0 x1 ≼ nat2' x0 x1) {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {loop2 loop2' : Nat → Nat → Option Nat → K Bool} (hloop2 : ∀ x0 x1 x2, loop2 x0 x1 x2 ≼ loop2' x0 x1 x2) {dl2 dl2' : Nat → Nat → Option Nat → K Bool} (hdl2 : ∀ x0 x1 x2, dl2 x0 x1 x2 ≼ dl2' x0 x1 x2) (a : Nat) (b : Nat) (A : Option Nat) :
    lazyRest2 natRule2 nat2 wc2 loop2 dl2 a b A  ≼ lazyRest2 natRule2' nat2' wc2' loop2' dl2' a b A  := by
  unfold lazyRest2; up [hnatRule2, hnat2, hwc2, hloop2, hdl2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply lazyRest2_up)

theorem lazyStep2_up (cmp : LvlCmp) {cvPi2 cvPi2' : Nat → Nat → K Bool} (hcvPi2 : ∀ x0 x1, cvPi2 x0 x1 ≼ cvPi2' x0 x1) {lam2 lam2' fin2 fin2' rest2 rest2' : Nat → Nat → Option Nat → K Bool}
    (hlam2 : ∀ x0 x1 x2, lam2 x0 x1 x2 ≼ lam2' x0 x1 x2) (hfin2 : ∀ x0 x1 x2, fin2 x0 x1 x2 ≼ fin2' x0 x1 x2) (hrest2 : ∀ x0 x1 x2, rest2 x0 x1 x2 ≼ rest2' x0 x1 x2) (a b : Nat) (A : Option Nat) :
    lazyStep2 cmp cvPi2 lam2 fin2 rest2 a b A ≼ lazyStep2 cmp cvPi2' lam2' fin2' rest2' a b A := by
  unfold lazyStep2; up [hcvPi2, hlam2, hfin2, hrest2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply lazyStep2_up)

theorem oneSided2_up {str str' : Nat → Nat → K (Option Nat)} (hstr : ∀ x0 x1, str x0 x1 ≼ str' x0 x1) {wcf2 wcf2' : Nat → K Nat} (hwcf2 : ∀ x0, wcf2 x0 ≼ wcf2' x0) (s : Nat) (u : Nat) :
    oneSided2 str wcf2 s u  ≼ oneSided2 str' wcf2' s u  := by
  unfold oneSided2; up [hstr, hwcf2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply oneSided2_up)


theorem unfoldN2_up {uw2 uw2' : Nat → K Nat} (h : ∀ v, uw2 v ≼ uw2' v) : ∀ n v, unfoldN2 uw2 n v ≼ unfoldN2 uw2' n v
  | 0, _ => Up.refl _
  | n + 1, v => kbind_le (h v) (unfoldN2_up h n)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply unfoldN2_up)

theorem meet2_up {uw2 uw2' : Nat → K Nat} (h : ∀ v, uw2 v ≼ uw2' v) (a b : Nat) : meet2 uw2 a b ≼ meet2 uw2' a b := by
  unfold meet2; up [h]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply meet2_up)

theorem go2_up {uw2 uw2' wh2 wh2' : Nat → K Nat} (h : ∀ v, uw2 v ≼ uw2' v) (hw : ∀ v, wh2 v ≼ wh2' v) (v : Nat) : go2 uw2 wh2 v ≼ go2 uw2' wh2' v := by
  unfold go2; up [h, hw]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply go2_up)

theorem deltaPhase2_up {stuck2 stuck2' : Nat → Nat → Option Nat → K Bool} (hstuck2 : ∀ x0 x1 x2, stuck2 x0 x1 x2 ≼ stuck2' x0 x1 x2) {os2 os2' : Nat → Nat → K (Option Nat)} (hos2 : ∀ x0 x1, os2 x0 x1 ≼ os2' x0 x1)
    {unfw2 unfw2' wh2 wh2' : Nat → K Nat} (hunfw2 : ∀ x0, unfw2 x0 ≼ unfw2' x0) (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {app2 app2' : Nat → Nat → K Bool} (happ2 : ∀ x0 x1, app2 x0 x1 ≼ app2' x0 x1)
    {loop2 loop2' : Nat → Nat → Option Nat → K Bool} (hloop2 : ∀ x0 x1 x2, loop2 x0 x1 x2 ≼ loop2' x0 x1 x2) (a b : Nat) (A : Option Nat) :
    deltaPhase2 stuck2 os2 unfw2 wh2 app2 loop2 a b A ≼ deltaPhase2 stuck2' os2' unfw2' wh2' app2' loop2' a b A := by
  unfold deltaPhase2; up [hstuck2, hos2, hunfw2, hwh2, happ2, hloop2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply deltaPhase2_up)

theorem end2_up {app2 app2' : Nat → Nat → K Bool} (happ2 : ∀ x0 x1, app2 x0 x1 ≼ app2' x0 x1) {lam2 lam2' more2 more2' : Nat → Nat → Option Nat → K Bool} (hlam2 : ∀ x0 x1 x2, lam2 x0 x1 x2 ≼ lam2' x0 x1 x2)
    (hmore2 : ∀ x0 x1 x2, more2 x0 x1 x2 ≼ more2' x0 x1 x2) (a b : Nat) (A : Option Nat) : end2 app2 lam2 more2 a b A ≼ end2 app2' lam2' more2' a b A := by
  unfold end2; up [happ2, hlam2, hmore2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply end2_up)

theorem stuck2_up {hd2 hd2' : Nat → Nat → K Bool} (hhd2 : ∀ x0 x1, hd2 x0 x1 ≼ hd2' x0 x1) {wcf2 wcf2' : Nat → K Nat} (hwcf2 : ∀ x0, wcf2 x0 ≼ wcf2' x0) {fin2 fin2' cv2 cv2' : Nat → Nat → Option Nat → K Bool}
    (hfin2 : ∀ x0 x1 x2, fin2 x0 x1 x2 ≼ fin2' x0 x1 x2) (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) (a b : Nat) (A : Option Nat) : stuck2 hd2 wcf2 fin2 cv2 a b A ≼ stuck2 hd2' wcf2' fin2' cv2' a b A := by
  unfold stuck2; up [hhd2, hwcf2, hfin2, hcv2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply stuck2_up)

theorem projLoop2_up {wc2 wc2' unf2 unf2' : Nat → K Nat} (hwc : ∀ v, wc2 v ≼ wc2' v) (hunf : ∀ v, unf2 v ≼ unf2' v) {app2 app2' : Nat → Nat → K Bool} (happ : ∀ a b, app2 a b ≼ app2' a b)
    {pr2 pr2' : Nat → Nat → Nat → K (Option Nat)} (hpr : ∀ s i v, pr2 s i v ≼ pr2' s i v) {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv : ∀ a b A, cv2 a b A ≼ cv2' a b A) (sn i a₀ b₀ : Nat) :
    ∀ n a b, projLoop2 wc2 unf2 app2 pr2 cv2 sn i a₀ b₀ n a b ≼ projLoop2 wc2' unf2' app2' pr2' cv2' sn i a₀ b₀ n a b := by
  intro n
  induction n with
  | zero => intro a b; unfold projLoop2; up [hwc, hunf, happ, hpr, hcv]
  | succ n ih => intro a b; unfold projLoop2; up [hwc, hunf, happ, hpr, hcv, ih]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply projLoop2_up)

theorem projRule2_up {wc2 wc2' unf2 unf2' : Nat → K Nat} (hwc : ∀ v, wc2 v ≼ wc2' v) (hunf : ∀ v, unf2 v ≼ unf2' v) {app2 app2' : Nat → Nat → K Bool} (happ : ∀ a b, app2 a b ≼ app2' a b)
    {pr2 pr2' : Nat → Nat → Nat → K (Option Nat)} (hpr : ∀ s i v, pr2 s i v ≼ pr2' s i v) {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv : ∀ a b A, cv2 a b A ≼ cv2' a b A) (sn i a b : Nat) :
    projRule2 wc2 unf2 app2 pr2 cv2 sn i a b ≼ projRule2 wc2' unf2' app2' pr2' cv2' sn i a b :=
  kbind_le (Up.refl _) fun n => projLoop2_up hwc hunf happ hpr hcv sn i a b n a b
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply projRule2_up)

theorem lamsRule2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) (d1 : Nat) (b1 : Nat) (f1 : Nat) (d2 : Nat) (b2 : Nat) (f2 : Nat) :
    lamsRule2 ops k cv2 cu2 d1 b1 f1 d2 b2 f2  ≼ lamsRule2 ops k' cv2' cu2' d1 b1 f1 d2 b2 f2  := by
  unfold lamsRule2; up [hcv2, hcu2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply lamsRule2_up)

theorem convUStep2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) {infp2 infp2' : Nat → K (T2 × Pend2)} (hinfp2 : ∀ x0, infp2 x0 ≼ infp2' x0) {chk2 chk2' : T2 → Nat → K Bool} (hchk2 : ∀ x0 x1, chk2 x0 x1 ≼ chk2' x0 x1) (a : Nat) (b : Nat) :
    convUStep2 ops k cv2 cu2 infp2 chk2 a b  ≼ convUStep2 ops k' cv2' cu2' infp2' chk2' a b  := by
  unfold convUStep2; up [hcv2, hcu2, hinfp2, hchk2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply convUStep2_up)

theorem cvMain2_up {same2 same2' : Nat → Nat → K Bool} (hsame2 : ∀ x0 x1, same2 x0 x1 ≼ same2' x0 x1) {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {lz2 lz2' : Nat → Nat → Option Nat → K Bool} (hlz2 : ∀ x0 x1 x2, lz2 x0 x1 x2 ≼ lz2' x0 x1 x2) (a : Nat) (b : Nat) (A : Option Nat) :
    cvMain2 same2 isp2 wc2 lz2 a b A  ≼ cvMain2 same2' isp2' wc2' lz2' a b A  := by
  unfold cvMain2; up [hsame2, hisp2, hwc2, hlz2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply cvMain2_up)

theorem cvShell_up {same2 same2' : Nat → Nat → K Bool} (hsame2 : ∀ x0 x1, same2 x0 x1 ≼ same2' x0 x1) {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {lz2 lz2' : Nat → Nat → Option Nat → K Bool} (hlz2 : ∀ x0 x1 x2, lz2 x0 x1 x2 ≼ lz2' x0 x1 x2) (a : Nat) (b : Nat) (A : Option Nat) :
    cvShell same2 isp2 wc2 lz2 a b A  ≼ cvShell same2' isp2' wc2' lz2' a b A  := by
  unfold cvShell; up [hsame2, hisp2, hwc2, hlz2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply cvShell_up)

theorem extMore2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv2 cv2' : Nat → Nat → Option Nat → K Bool} (hcv2 : ∀ x0 x1 x2, cv2 x0 x1 x2 ≼ cv2' x0 x1 x2) {cu2 cu2' : Nat → Nat → K Bool} (hcu2 : ∀ x0 x1, cu2 x0 x1 ≼ cu2' x0 x1) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) {ap2 ap2' : Nat → List Nat → K Nat} (hap2 : ∀ x0 x1, ap2 x0 x1 ≼ ap2' x0 x1) (a : Nat) (b : Nat) (A : Option Nat) :
    extMore2 ops k cv2 cu2 wh2 ap2 a b A  ≼ extMore2 ops k' cv2' cu2' wh2' ap2' a b A  := by
  unfold extMore2; up [hcv2, hcu2, hwh2, hap2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply extMore2_up)

theorem more2_up {ext2 ext2' : Nat → Nat → Option Nat → K Bool} (hext2 : ∀ x0 x1 x2, ext2 x0 x1 x2 ≼ ext2' x0 x1 x2) {seta2 seta2' : Nat → Nat → K Bool} (hseta2 : ∀ x0 x1, seta2 x0 x1 ≼ seta2' x0 x1) {unit2 unit2' : Nat → Nat → Option Nat → K Bool} (hunit2 : ∀ x0 x1 x2, unit2 x0 x1 x2 ≼ unit2' x0 x1 x2) (a : Nat) (b : Nat) (A : Option Nat) :
    more2 ext2 seta2 unit2 a b A  ≼ more2 ext2' seta2' unit2' a b A  := by
  unfold more2; up [hext2, hseta2, hunit2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply more2_up)

end ConPanqueque.Lift.Mono
