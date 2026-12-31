import ConPanqueque.Lift.Checker.MachThm
import ConLeche.Verify.Frontend.FileFalse

/-!
# the main theorems, as con-leche states them

con-leche's theorems about a lean4export file (`main_json_model`, `main_no_False`) say of an
accepted file `b`:

* con-leche's reader reads it (`parseChunks [b] = .ok r`), and its records have a model in every
  set theory (`IsModel V model (· ∈ constantsOf r.decls.toList)`): one set per constant and list
  of universe levels, under which every constant is a member of what its type denotes, every
  definition is what its value denotes, and every recursor computes by its rules;
* it is no file that declares a theorem of type `False` (`jsonWithTheoremFalse [b]`).

Here the same is said of the machine code: **`mach_json_model`**, **`mach_no_False`** for one
process, and **`mach_pool_json_model`**, **`mach_pool_no_False`** for a pool.  The conclusions
are con-leche's, word for word; only the accepting run is another: the behaviour of the x86-64
machine with the compiler's output shows the verdict "accepted" (`Accepts`).

`hsz` asks that the file is smaller than the address space of the platform on which con-leche's
reader is meant; on a 64-bit platform every file that the program takes is (`fits64`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open Flapjack.Compiler.Backend Flapjack.Compiler.Backend.BackendProof
    Flapjack.Basis.Pure.MlString Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.X64Config Flapjack.Compiler.Encoders.X64
    Flapjack.Pancake.Proofs.PanToTarget Flapjack.Pancake.PanToTarget
open ConLeche ConLeche.Frontend

universe w

/-- The bytes of a file. -/
abbrev fileB (b : ByteArray) : List UInt8 := b.data.toList

theorem fits64 (h : System.Platform.numBits = 64) {b : ByteArray}
    (hb : (fileB b).length + 1024 ≤ 17112760320) : b.size < USize.size := by
  have e : b.size = (fileB b).length := (Array.length_toList (xs := b.data)).symm
  have : USize.size = 2 ^ 64 := by rw [USize.size, h]
  rw [this, e]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 1024) hb) (by decide)

section
variable {V : Type w} [SetTheory V] {b : ByteArray}

/-- con-leche's reader, on the bytes. -/
theorem chunks_of (hsz : b.size < USize.size) {st : StateD}
    (h : parseLines StateD.init (fileB b) 0 = some st) :
    parseChunks [b] = .ok (ParseResultD.ofState st) := by
  have e : concatBytes [b] = b := by simp [concatBytes]
  have := parseChunks_toOption [b] (by rw [e]; exact hsz)
  rw [e, bytes_eq_of_size_lt hsz, h] at this
  cases hp : parseChunks [b] with
  | error _ => rw [hp] at this; exact nomatch this
  | ok r => rw [hp] at this; exact congrArg _ (Option.some.inj this)

/-- **The records of a sound file have a model.** -/
theorem Sound.json_model (hsz : b.size < USize.size) (h : Sound V (fileB b)) :
    ∃ r, parseChunks [b] = .ok r ∧ ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList) := by
  obtain ⟨st, Ds, h1, h2, ⟨model, h3⟩, -⟩ := h
  refine ⟨_, chunks_of hsz h1, model, h3.anti fun c hc => ?_⟩
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  exact mem_constantsOf.2 ⟨d, h2 d (Array.mem_toList_iff.1 hd), hc⟩

/-- **A sound file declares no theorem of type `False`.** -/
theorem Sound.no_False (hsz : b.size < USize.size) (h : Sound V (fileB b))
    (hF : jsonWithTheoremFalse [b]) : False := by
  obtain ⟨st, Ds, h1, h2, -, -, h3⟩ := h
  obtain ⟨cv, vl, hty, hm⟩ := parseChunks_jsonWithTheoremFalse hF (chunks_of hsz h1)
  exact h3 _ ((Driver.mem_streamEnv_consts Ds _).2
    (.inl ⟨_, h2 _ hm, List.mem_singleton_self _⟩)) hty
end

section
variable (V : Type w) [SetTheory V] {σ : Type}
variable {col : List (Option (Spt Nat))} {lay : Spt (Spt Nat)} {source : String}
    {out : X64.NativeSource.Output} (hcomp : X64.NativeSource.compile col lay source = .ok out)
    {parsed : List (Decl (BitVec 64))}
    (hparse : Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source = .ok parsed)
    {inl : MlS → Bool} (hdecl : parsed.map declToHOL = declsNm inl) {b : ByteArray}
    {pl : List UInt8} {mem : W → HolWordLab 64} {shd : W → Prop}
include hcomp hparse hdecl

theorem mach_sound {mc : MachineConfig 64 X64State X64Projection} {ms : X64State}
    (hL : Loaded out mc ms (fileB b) pl mem shd) {φ : HolFfiState σ} (hf : FfiOk φ)
    (io : φ.ioEvents = []) {N : W} (h1 : AnsOk (fun _ => 1) N φ claimN)
    {PA : W → W → Prop} (hag : TwoOk PA φ agreeN)
    (hsp : TwoOk (fun _ f => f = 0 ∨ f = 1) φ spawnN) (hacc : Accepts mc φ ms) :
    Sound V (fileB b) := by
  obtain ⟨bh, ev, b1, b2, b3, b4⟩ := hacc
  exact BehAll.evIn (mach_main V hcomp hparse hdecl hL hf io h1 hag hsp b1) b2 b3 b4

/-- **An accepted file's records have a model** (con-leche's `main_json_model`), for one
process: if the machine with the file `b` in its memory shows the verdict "accepted", then
con-leche's reader reads `b` as records that have a model in every set theory. -/
theorem mach_json_model {mc : MachineConfig 64 X64State X64Projection} {ms : X64State}
    (hL : Loaded out mc ms (fileB b) pl mem shd) {φ : HolFfiState σ} (hf : FfiOk φ)
    (io : φ.ioEvents = []) {N : W} (h1 : AnsOk (fun _ => 1) N φ claimN)
    {PA : W → W → Prop} (hag : TwoOk PA φ agreeN)
    (hsp : TwoOk (fun _ f => f = 0 ∨ f = 1) φ spawnN) (hsz : b.size < USize.size)
    (h : Accepts mc φ ms) :
    ∃ r, parseChunks [b] = .ok r ∧ ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList) :=
  (mach_sound V hcomp hparse hdecl hL hf io h1 hag hsp h).json_model hsz

include V in
/-- **No accepted file declares a theorem of type `False`** (con-leche's `main_no_False`),
for one process. -/
theorem mach_no_False {mc : MachineConfig 64 X64State X64Projection} {ms : X64State}
    (hL : Loaded out mc ms (fileB b) pl mem shd) {φ : HolFfiState σ} (hf : FfiOk φ)
    (io : φ.ioEvents = []) {N : W} (h1 : AnsOk (fun _ => 1) N φ claimN)
    {PA : W → W → Prop} (hag : TwoOk PA φ agreeN)
    (hsp : TwoOk (fun _ f => f = 0 ∨ f = 1) φ spawnN) (hsz : b.size < USize.size)
    (h : Accepts mc φ ms) (hF : jsonWithTheoremFalse [b]) : False :=
  (mach_sound V hcomp hparse hdecl hL hf io h1 hag hsp h).no_False hsz hF

/-- **An accepted file's records have a model**, for a pool of processes. -/
theorem mach_pool_json_model {ι : Type}
    {mc : ι → MachineConfig 64 X64State X64Projection} {ms : ι → X64State}
    (hL : ∀ p, Loaded out (mc p) (ms p) (fileB b) pl mem shd)
    {φ : ι → HolFfiState σ} {ans : ι → W → BitVec 8} {K : W → W} {M F : ι → W} {M0 F0 : W}
    (hP : PoolOk φ ans K M F M0 F0) (io : ∀ p, (φ p).ioEvents = [])
    (hsz : b.size < USize.size) (h : PoolAcc ans M F M0 fun p => Accepts (mc p) (φ p) (ms p)) :
    ∃ r, parseChunks [b] = .ok r ∧ ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList) :=
  (mach_pool V hcomp hparse hdecl hL hP io h).json_model hsz

include V in
/-- **No accepted file declares a theorem of type `False`**, for a pool of processes. -/
theorem mach_pool_no_False {ι : Type}
    {mc : ι → MachineConfig 64 X64State X64Projection} {ms : ι → X64State}
    (hL : ∀ p, Loaded out (mc p) (ms p) (fileB b) pl mem shd)
    {φ : ι → HolFfiState σ} {ans : ι → W → BitVec 8} {K : W → W} {M F : ι → W} {M0 F0 : W}
    (hP : PoolOk φ ans K M F M0 F0) (io : ∀ p, (φ p).ioEvents = [])
    (hsz : b.size < USize.size) (h : PoolAcc ans M F M0 fun p => Accepts (mc p) (φ p) (ms p))
    (hF : jsonWithTheoremFalse [b]) : False :=
  (mach_pool V hcomp hparse hdecl hL hP io h).no_False hsz hF
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.mach_json_model
#print axioms ConPanqueque.Lift.Front.mach_no_False
#print axioms ConPanqueque.Lift.Front.mach_pool_json_model
#print axioms ConPanqueque.Lift.Front.mach_pool_no_False
