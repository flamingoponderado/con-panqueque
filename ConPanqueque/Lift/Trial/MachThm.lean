import ConPanqueque.Lift.Trial.PanThm
import Flapjack.Pancake.Proofs.PanToTarget.X64NativeCLICorrect

/-!
# Trial: the machine code

What the compiler makes of the program's text, loaded as it asks to be, shows a verdict "accepted" only for a sound input: `mach_main` for one process, **`mach_pool`** for a pool that shares the records.  The behaviours are those of the
x86-64 model (`machineSemHOL`); the step from the program's semantics to them is the compiler's theorem (`x64NativeSourceCompile_correct`).

What is assumed: that the text parses to the declarations of `Nm.prog` (checked by a program, `ImportCheck`), that the code, the memory and the registers are as `Loaded` says when `main` starts, and that the outside answers as `FfiOk`, `AnsOk` and `TwoOk` say (for a pool: `PoolOk`, `PoolAcc`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open Flapjack.Compiler.Backend Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.X64Config Flapjack.Compiler.Encoders.X64 Flapjack.Pancake.Proofs.PanToTarget Flapjack.Pancake.PanToTarget
open ConLeche (SetTheory)

set_option maxRecDepth 20000

/-! ## Behaviours -/

/-- The event is one of the behaviour's. -/
def EvIn (ev : HolIoEvent) : HolBehaviour → Prop
  | .diverge ll => ∃ n, HolLList.lnth n ll = some ev
  | .terminate _ l => ev ∈ l
  | .fail => False

theorem BehAll.evIn {G : HolIoEvent → Prop} {ev : HolIoEvent} : ∀ {b : HolBehaviour}, BehAll G b → EvIn ev b → G ev
  | .diverge _, h, ⟨n, e⟩ => h n ev e
  | .terminate _ _, h, e => h ev e
  | .fail, h, _ => h.elim

/-- Running out of room only cuts events off. -/
theorem behAll_ext {G : HolIoEvent → Prop} {r b : HolBehaviour} {p : Bool} (h : BehAll G r) (e : extendWithResourceLimitPrimeHOL p (fun b' => b' = r) b) : BehAll G b := by
  have key : extendWithResourceLimitHOL (fun b' => b' = r) b → BehAll G b := by
    rintro (rfl | ⟨ev, o, c, rfl, rfl, h2⟩ | ⟨ev, t, rfl, rfl, h2⟩)
    · exact h
    · exact fun x hx => h x (h2.subset hx)
    · intro x hx
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
      exact h n x (HolLList.lprefix_lnth h2 (by rw [HolLList.lnth_eq_rep]; exact (HolLList.fromList_rep _ _).trans hn))
  cases p with
  | true => exact (show b = r from e) ▸ h
  | false => exact key e

/-! ## What the compiler asks of the program -/

theorem mainFirst_perm {P : List (DeclHOL 64)} (h : ∃ fi : FunDeclHOL 64, .function fi ∈ P ∧ fi.name = ofString "main") : (mainFirstHOL P).Perm P := by
  obtain ⟨b, fi, r, rfl, -, e⟩ := mainFirstHOL_of_main P h
  rw [e]; exact List.perm_middle.symm

/-- The function of a declaration. -/
def funOf : DeclHOL 64 → Option (MlS × List (MlS × ShapeHOL) × ProgHOL 64 × ShapeHOL)
  | .function d => some (d.name, d.params, d.body, d.returnShape)
  | _ => none

theorem functions_eq : ∀ l : List (DeclHOL 64), functionsHOL l = l.filterMap funOf
  | [] => rfl
  | .function d :: l => by rw [functionsHOL, functions_eq l]; rfl
  | .decl _ _ _ :: l => by rw [functionsHOL, functions_eq l]; rfl
  | .exnDecl _ _ :: l => by rw [functionsHOL, functions_eq l]; rfl
  | .name _ _ :: l => by rw [functionsHOL, functions_eq l]; rfl

/-- A declaration of a function or of an exception. -/
def plainD : DeclHOL 64 → Bool
  | .function _ => true
  | .exnDecl _ _ => true
  | _ => false

theorem plain_shapes : ∀ {l : List (DeclHOL 64)}, (∀ d ∈ l, plainD d = true) → decShapesHOL l = []
  | [], _ => rfl
  | .function _ :: l, h => plain_shapes (l := l) fun d hd => h d (List.mem_cons_of_mem _ hd)
  | .exnDecl _ _ :: l, h => plain_shapes (l := l) fun d hd => h d (List.mem_cons_of_mem _ hd)
  | .decl _ _ _ :: _, h => nomatch h _ List.mem_cons_self
  | .name _ _ :: _, h => nomatch h _ List.mem_cons_self

theorem plain_names (c : StructContextExact) : ∀ {l : List (DeclHOL 64)}, (∀ d ∈ l, plainD d = true) → decsStcnamesHOLExact c l = some c
  | [], _ => rfl
  | .function _ :: l, h => plain_names c (l := l) fun d hd => h d (List.mem_cons_of_mem _ hd)
  | .exnDecl _ _ :: l, h => plain_names c (l := l) fun d hd => h d (List.mem_cons_of_mem _ hd)
  | .decl _ _ _ :: _, h => nomatch h _ List.mem_cons_self
  | .name _ _ :: _, h => nomatch h _ List.mem_cons_self

theorem prog_panops : (Nm.prog.all fun e => everyExpListHOL panopArityTwoHOL (expsOfHOL e.2.2)) = true := by decide +kernel
theorem prog_params : (Nm.prog.all fun e => decide (e.2.1.Nodup)) = true := by decide +kernel
theorem prog_main : (Nm.prog.map Prod.fst).contains (ofString "main") = true := by decide +kernel

section
variable (inl : MlS → Bool)

theorem mem_decls {d : DeclHOL 64} (h : d ∈ declsNm inl) : (∃ x, d = .exnDecl x .one) ∨ ∃ e ∈ Nm.prog, d = .function ⟨e.1, inl e.1, false, e.2.1.map (·, .one), e.2.2, .one⟩ := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact .inl ⟨x, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact .inr ⟨e, he, rfl⟩

theorem decls_main : ∃ fi : FunDeclHOL 64, .function fi ∈ declsNm inl ∧ fi.name = ofString "main" := by
  obtain ⟨e, he, e1⟩ := List.mem_map.1 (List.contains_iff_mem.1 prog_main)
  exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem he), e1⟩

theorem decls_plain : ∀ d ∈ mainFirstHOL (declsNm inl), plainD d = true := fun d hd => by
  rcases mem_decls inl ((mainFirst_perm (decls_main inl)).mem_iff.1 hd) with ⟨x, rfl⟩ | ⟨e, -, rfl⟩ <;> rfl

theorem decls_good : pancakeGoodCodeHOL (mainFirstHOL (declsNm inl)) = true :=
  List.all_eq_true.2 fun d hd => by
    rcases mem_decls inl ((mainFirst_perm (decls_main inl)).mem_iff.1 hd) with ⟨x, rfl⟩ | ⟨e, he, rfl⟩
    · rfl
    · exact List.all_eq_true.1 prog_panops e he

theorem funs_perm : (functionsHOL (mainFirstHOL (declsNm inl))).Perm (functionsHOL (declsNm inl)) := by
  rw [functions_eq, functions_eq]; exact (mainFirst_perm (decls_main inl)).filterMap _

theorem funs_decls : functionsHOL (declsNm inl) = Nm.prog.map fun e => (e.1, e.2.1.map (·, .one), e.2.2, .one) := by
  rw [functions_eq, declsNm, declsOf, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  rw [show (Nm.exns.filterMap (funOf ∘ fun x => DeclHOL.exnDecl x .one)) = [] from List.filterMap_eq_nil_iff.2 fun _ _ => rfl, List.nil_append]
  exact List.filterMap_eq_map ▸ rfl

theorem decls_params : distinctParamsHOL (functionsHOL (mainFirstHOL (declsNm inl))) := fun x hx => by
  have hx := (funs_perm inl).mem_iff.1 hx
  rw [funs_decls] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  have := of_decide_eq_true (List.all_eq_true.1 prog_params e he)
  exact List.pairwise_map.2 (this.imp fun h c => h (Prod.mk.inj c).1)

theorem decls_nodup : ((functionsHOL (mainFirstHOL (declsNm inl))).map Prod.fst).Nodup := by
  refine (((funs_perm inl).map Prod.fst).nodup_iff).2 ?_
  rw [funs_decls, List.map_map]; exact nm_nodup

theorem decls_eids : sizeOfEidsHOL (mainFirstHOL (declsNm inl)) < 2 ^ 64 := by
  have h1 : (mainFirstHOL (declsNm inl)).length = Nm.exns.length + Nm.prog.length := by
    rw [(mainFirst_perm (decls_main inl)).length_eq, declsNm, declsOf, List.length_append, List.length_map, List.length_map]
  have h2 : Nm.exns.length + Nm.prog.length < 2 ^ 64 := by decide +kernel
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (h1 ▸ h2)
end

/-! ## The program when it is loaded -/

/-- The words of the heap: a page for the compiler's own words, and the program's memory. -/
def heapA : W → Prop := StackRemove.addresses 1073737728 41741713920

theorem heapA_iff (x : W) : heapA x ↔ x.toNat % 8 = 0 ∧ 1073737728 ≤ x.toNat ∧ x.toNat < 335007449088 := by
  unfold heapA
  rw [StackRemove.mem_addresses]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : (1073737728 + BitVec.ofNat 64 i * StackRemove.bytesInWord 64 : W).toNat = 1073737728 + 8 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, show (StackRemove.bytesInWord 64).toNat = 8 from rfl, BitVec.toNat_ofNat, show (1073737728 : W).toNat = 1073737728 from rfl]; omega
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(x.toNat - 1073737728) / 8, by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (StackRemove.bytesInWord 64).toNat = 8 from rfl, BitVec.toNat_ofNat, show (1073737728 : W).toNat = 1073737728 from rfl]; omega

variable {σ : Type}

/-- The state of the program's semantics that belongs to a loaded machine. -/
def startSt (mem : W → HolWordLab 64) (shd : W → Prop) (φ : HolFfiState σ) : PState σ where
  locals := HolFiniteMapExact.empty
  globals := HolFiniteMapExact.empty
  structs := []
  code := HolFiniteMapExact.empty
  eshapes := HolFiniteMapExact.empty
  memory := mem
  memaddrs := heapA
  shMemaddrs := shd
  clock := 0
  be := false
  ffi := φ
  baseAddr := 1073737728
  topAddr := 335007449088

/-- **The machine when `main` starts**: the code, the bitmaps and the memory are where the compiler's theorem asks for them (`panInstalled`), the heap is the 311 GiB (and a page) that end at 335007449088, at least 2040 bytes of stack follow it, and the memory
holds the two texts and otherwise zeros. -/
structure Loaded (out : X64.NativeSource.Output) (mc : MachineConfig 64 X64State X64Projection) (ms : X64State) (l pl : List UInt8) (mem : W → HolWordLab 64) (shd : W → Prop) : Prop where
  conf : isX64MachineConfig mc
  lo : mc.target.getReg ms mc.lenReg = 1073737728
  hi : mc.target.getReg ms mc.ptr2Reg = 335007449088
  stk : 335007451128 ≤ (mc.target.getReg ms mc.len2Reg).toNat
  inst : ∃ bytes bitmaps c' cbspace dataSp, out.artifact = some (bytes, bitmaps, c') ∧
    panInstalled bytes cbspace bitmaps dataSp c'.labConf.ffiNames (heapRegs pancakeX64BackendConfig.stackConf.regNames) mc c'.labConf.shmemExtra ms (wlabWlocExact ∘ mem) heapA shd
  txt : InMem (unwM mem) l pl

theorem Loaded.start {out : X64.NativeSource.Output} {mc : MachineConfig 64 X64State X64Projection} {ms : X64State} {l pl : List UInt8} {mem : W → HolWordLab 64} {shd : W → Prop} (h : Loaded out mc ms l pl mem shd) {φ : HolFfiState σ}
    (hf : FfiOk φ) (io : φ.ioEvents = []) : PanStart (startSt mem shd φ) l pl where
  code := rfl
  eshapes := rfl
  locals := rfl
  be := rfl
  dom := fun a a1 a2 a3 => (heapA_iff a).2 ⟨a1, by omega, a3⟩
  mem := h.txt
  ffi := hf
  io := io

/-- **The compiler's theorem, for this program.** -/
theorem Loaded.beh {col : List (Option (Spt Nat))} {lay : Spt (Spt Nat)} {source : String} {out : X64.NativeSource.Output} (hcomp : X64.NativeSource.compile col lay source = .ok out)
    {parsed : List (Decl (BitVec 64))} (hparse : Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source = .ok parsed) {inl : MlS → Bool} (hdecl : parsed.map declToHOL = declsNm inl)
    {mc : MachineConfig 64 X64State X64Projection} {ms : X64State} {l pl : List UInt8} {mem : W → HolWordLab 64} {shd : W → Prop} (h : Loaded out mc ms l pl mem shd) {φ : HolFfiState σ}
    {G : HolIoEvent → Prop} (hG : BehAll G (semanticsDecls (startSt mem shd φ) (nm [109, 97, 105, 110]) (declsNm inl))) {b : HolBehaviour} (hb : machineSemHOL mc φ ms b) : BehAll G b := by
  obtain ⟨parsed', e1, e2, -⟩ := x64NativeSourceCompile_ok hcomp
  obtain rfl : parsed = parsed' := Except.ok.inj (hparse.symm.trans e1)
  rw [hdecl] at e2
  obtain ⟨bytes, bitmaps, c', cb, dsp, i1, i2⟩ := h.inst
  have pl := decls_plain inl
  have hm : ofString "main" = nm [109, 97, 105, 110] := by decide +kernel
  have hbe : mc.target.config.bigEndian = false := by rw [h.conf.1]; rfl
  have hs : (decShapesHOL out.declarations) = [] := by rw [e2]; exact plain_shapes pl
  refine behAll_ext hG (hdecl ▸ hm ▸ x64NativeSourceCompile_correct (σ := σ) parsed hcomp hparse mc bytes bitmaps c' _ (startSt mem shd φ) ms 0 41741713920 _ _ φ cb dsp (ofString "main") h.conf (by rw [hdecl]; exact decls_main inl)
    ⟨i1, rfl, by rw [e2]; exact decls_good inl, by rw [e2]; exact decls_params inl, by rw [e2]; exact decls_nodup inl, rfl, rfl, rfl, by rw [e2]; exact decls_eids inl, rfl, by rw [h.lo]; decide, by dsimp only; rw [hs]; rfl, by rw [h.lo, h.hi]; decide, h.lo,
      ?_, by rw [h.hi]; show 41741713920 = (335007449088 + -1 * 1073737728 : W).toNat / 8; decide +kernel, by show (335007449088 : W) = 1073737728 + wordSemBytesInWord * 41741713920 - BitVec.ofNat 64 (0 * 64 / 8); decide +kernel, by decide, h.lo ▸ rfl, by rw [h.lo, h.hi]; decide +kernel, rfl, rfl, by rw [h.lo, h.hi]; decide, ?_, by rw [h.lo, h.hi]; decide +kernel, rfl, hbe, i2, rfl, ?_⟩ b hb)
  · unfold globalsAllocatableHOL
    dsimp only
    rw [hs, e2, plain_names [] pl]
    refine ⟨by simp, fun a ⟨_, c⟩ => c, fun c => ?_, by decide⟩
    have := (heapA_iff (335007449088 + StackRemove.bytesInWord 64 * BitVec.ofNat 64 0 : W)).1 c
    exact absurd this.2.2 (by decide +kernel)
  · have := h.stk
    rw [h.hi, BitVec.le_def, BitVec.toNat_sub]
    rw [show ((wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 StackRemove.maxStackAlloc).toNat = 2040 from rfl, show (335007449088 : W).toNat = 335007449088 from rfl]
    have := (mc.target.getReg ms mc.len2Reg).isLt
    omega
  · rw [hdecl, hm]
    intro c; rw [c] at hG; exact hG

universe w
variable (V : Type w) [SetTheory V]

section
variable {col : List (Option (Spt Nat))} {lay : Spt (Spt Nat)} {source : String} {out : X64.NativeSource.Output} (hcomp : X64.NativeSource.compile col lay source = .ok out)
  {parsed : List (Decl (BitVec 64))} (hparse : Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source = .ok parsed) {inl : MlS → Bool} (hdecl : parsed.map declToHOL = declsNm inl) {l pl : List UInt8} {mem : W → HolWordLab 64} {shd : W → Prop}
include hcomp hparse hdecl

/-- **The machine code is sound, for one process**: no behaviour of the loaded machine is a failure, and a verdict "accepted" is among its events only for a sound input. -/
theorem mach_main {mc : MachineConfig 64 X64State X64Projection} {ms : X64State} (hL : Loaded out mc ms l pl mem shd) {φ : HolFfiState σ} (hf : FfiOk φ) (io : φ.ioEvents = []) {N : W} (h1 : AnsOk (fun _ => 1) N φ claimN)
    {PA : W → W → Prop} (hag : TwoOk PA φ agreeN) (hsp : TwoOk (fun _ f => f = 0 ∨ f = 1) φ spawnN)
    {b : HolBehaviour} (hb : machineSemHOL mc φ ms b) : BehAll (EvP (Sound V l)) b :=
  hL.beh hcomp hparse hdecl (main_decls V (hL.start hf io) h1 hag hsp inl) hb

/-- That the machine shows a verdict "accepted". -/
def Accepts (mc : MachineConfig 64 X64State X64Projection) (φ : HolFfiState σ) (ms : X64State) : Prop := ∃ b ev, machineSemHOL mc φ ms b ∧ EvIn ev b ∧ ev.name = .extCall vdName ∧ codeZ ev

/-- **The machine code is sound, for a pool of processes**: if for every position of the records some process that shows "accepted" was told that it is its own, before any stop, and one of them has read the whole input, then the input is sound.
The others may have stopped reading and work on what they had read. -/
theorem mach_pool {ι : Type} {mc : ι → MachineConfig 64 X64State X64Projection} {ms : ι → X64State} (hL : ∀ p, Loaded out (mc p) (ms p) l pl mem shd) {φ : ι → HolFfiState σ} {ans : ι → W → BitVec 8} {K : W → W} {M F : ι → W} {M0 F0 : W}
    (hP : PoolOk φ ans K M F M0 F0)
    (io : ∀ p, (φ p).ioEvents = []) (hN : PoolAcc ans M F M0 fun p => Accepts (mc p) (φ p) (ms p)) : Sound V l := by
  obtain ⟨p0, -, -⟩ := hN.one
  refine pool_decls V ((hL p0).start (hP.ok p0) (io p0)) inl hP io hN fun p ⟨b, ev, b1, b2, b3, b4⟩ G hG => ?_
  exact ⟨ev, BehAll.evIn ((hL p).beh hcomp hparse hdecl hG b1) b2, b3, b4⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.mach_main
#print axioms ConPanqueque.Lift.Front.mach_pool
