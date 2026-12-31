import ConPanqueque.Lift.Exp

/-!
# Lift kit, part 3: the monad `PM` and the denotation of statements

`PM σ α = St σ → Out σ α`.  An outcome is a normal result, an exception with its word, a
time-out, a final FFI event (these four keep the state: a handler continues with it, and the
top theorem reads the FFI trace), or `fault`, which is where the Pancake semantics gives
`error`.

`den Φ ns p vs` is the denotation of the statement `p` with locals `ns ↦ vs`; its result is a
control outcome `SR` (fall through, `break`, `continue` with the new locals, or `return w`).
`Φ g ws` is the meaning of the function `g` at arguments `ws` (`none`: no such function or a
wrong argument count).  `den` is structural in `p`, so on a concrete body it normalises, by
rewriting with its own equations, to a term of the combinators below.

The clock is in the state and is the Pancake clock: a loop iteration and a call take one unit;
nothing else is needed for termination.  `fn P n` is the meaning of the functions of a program
`P` by recursion on a level `n`; `F P` is the level-free meaning, `fn P (clock + 1)`.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

inductive Out (σ : Type) (α : Type) where
  | ret (a : α) (s : St σ)
  | exn (id : MlS) (w : W) (s : St σ)
  | timeout (s : St σ)
  | final (ev : HolFinalEvent) (s : St σ)
  | fault

abbrev PM (σ : Type) (α : Type) := St σ → Out σ α

/-- Control outcome of a statement. -/
inductive SR where
  | norm (vs : List W)
  | brk (vs : List W)
  | cont (vs : List W)
  | retv (w : W)

namespace PM

def pure {α : Type} (a : α) : PM σ α := fun s => .ret a s

def bind {α β : Type} (m : PM σ α) (k : α → PM σ β) : PM σ β := fun s =>
  match m s with
  | .ret a s' => k a s'
  | .exn id w s' => .exn id w s'
  | .timeout s' => .timeout s'
  | .final ev s' => .final ev s'
  | .fault => .fault

instance : Monad (PM σ) where
  pure := PM.pure
  bind := PM.bind

def fault {α : Type} : PM σ α := fun _ => .fault
def throw {α : Type} (id : MlS) (w : W) : PM σ α := fun s => .exn id w s

/-- Evaluate something that reads the state and may err, then continue. -/
def ev {α β : Type} (f : St σ → Option α) (k : α → PM σ β) : PM σ β := fun s =>
  match f s with
  | some a => k a s
  | none => .fault

/-- Change the memory by an operation that may err. -/
def upd {α : Type} (f : (W → W) → Option (W → W)) (k : PM σ α) : PM σ α := fun s =>
  match f s.mem with
  | some m => k { s with mem := m }
  | none => .fault

/-- `p ; q`. -/
def seqS (m : PM σ SR) (k : List W → PM σ SR) : PM σ SR := fun s =>
  match m s with
  | .ret (.norm vs) s' => k vs s'
  | o => o

/-- Leave the scope of a declaration: `f` drops the declared variable. -/
def popS (f : List W → List W) (m : PM σ SR) : PM σ SR := fun s =>
  match m s with
  | .ret (.norm vs) s' => .ret (.norm (f vs)) s'
  | .ret (.brk vs) s' => .ret (.brk (f vs)) s'
  | .ret (.cont vs) s' => .ret (.cont (f vs)) s'
  | o => o

/-- The loop with `n` iterations of fuel; `PM.while` gives it the clock. -/
def whileN (cond : List W → St σ → Option W) (body : List W → PM σ SR) :
    Nat → List W → PM σ SR
  | n, vs => fun s =>
    match cond vs s with
    | none => .fault
    | some w =>
      if w = 0 then .ret (.norm vs) s
      else if s.clock = 0 then .timeout s
      else match n with
        | 0 => .fault
        | n + 1 =>
          match body vs s.dec with
          | .ret (.norm vs') s' => whileN cond body n vs' s'
          | .ret (.cont vs') s' => whileN cond body n vs' s'
          | .ret (.brk vs') s' => .ret (.norm vs') s'
          | o => o

def «while» (cond : List W → St σ → Option W) (body : List W → PM σ SR) (vs : List W) :
    PM σ SR := fun s => whileN cond body s.clock vs s

/-- A call: one clock unit, then the callee; the continuations see its result or exception. -/
def call {α : Type} (m : PM σ W) (onRet : W → PM σ α) (onExn : MlS → W → PM σ α) : PM σ α := fun s =>
  if s.clock = 0 then .timeout s
  else match m s.dec with
    | .ret w s' => onRet w s'
    | .exn id w s' => onExn id w s'
    | .timeout s' => .timeout s'
    | .final ev s' => .final ev s'
    | .fault => .fault

def tick (k : PM σ SR) : PM σ SR := fun s => if s.clock = 0 then .timeout s else k s.dec

/-- An FFI call: the two byte arrays are read from memory, the second is written back. -/
noncomputable def ffi (C : Ctx) (f : MlS) (a1 l1 a2 l2 : W) (k : PM σ SR) : PM σ SR := fun s =>
  match readBytearrayWordHOL (byteWidth := 8) a1 l1.toNat
          (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C) (fun _ => Classical.propDecidable _) false),
        readBytearrayWordHOL (byteWidth := 8) a2 l2.toNat
          (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C) (fun _ => Classical.propDecidable _) false) with
  | some b1, some b2 =>
    match callFFIHOL s.ffi (.extCall f) b1 b2 with
    | .final ev => .final ev s
    | .ret ffi' nb =>
      k { s with
          mem := unwM (@panWriteBytearrayWord8HOL 64 _ a2 nb (wrapM s.mem) (Dom C)
            (fun _ => Classical.propDecidable _) false)
          ffi := ffi' }
  | _, _ => .fault

/-- The result of a function body: it must `return`. -/
def retS (m : PM σ SR) : PM σ W := fun s =>
  match m s with
  | .ret (.retv w) s' => .ret w s'
  | .ret _ _ => .fault
  | .exn id w s' => .exn id w s'
  | .timeout s' => .timeout s'
  | .final ev s' => .final ev s'
  | .fault => .fault

end PM

/-- Locals after the scope of `x` (declared on top of `ns ↦ vs`) is left: the top entry is
dropped, and a variable of the same name that was shadowed gets its old value back (this is what
the semantics does; in a body that never touches the shadowed variable it changes nothing). -/
def unpush (ns : List MlS) (x : MlS) (vs : List W) (vs' : List W) : List W :=
  match idx ns x with
  | some i => vs'.tail.set i (vs.getD i 0)
  | none => vs'.tail

/-- Assignment to a declared local. -/
def setL (ns : List MlS) (x : MlS) (vs : List W) (w : W) (k : List W → PM σ SR) : PM σ SR :=
  match idx ns x with
  | some i => k (vs.set i w)
  | none => PM.fault

/-! ## The fragment of statements -/

def isOne : ShapeHOL → Bool
  | .one => true
  | _ => false

/-- Statements of the word fragment; `exns` are the declared exceptions (all of shape one). -/
def WfP (exns : List MlS) : ProgHOL 64 → Bool
  | .skip => true
  | .break => true
  | .continue => true
  | .tick => true
  | .annot _ _ => true
  | .dec _ sh e b => isOne sh && WfE e && WfP exns b
  | .assign k _ e => k == .local && WfE e
  | .store a e => WfE a && WfE e
  | .store32 a e => WfE a && WfE e
  | .storeByte a e => WfE a && WfE e
  | .seq p q => WfP exns p && WfP exns q
  | .ite c p q => WfE c && WfP exns p && WfP exns q
  | .while c b => WfE c && WfP exns b
  | .call none _ args => WfEs args
  | .call (some (none, none)) _ args => WfEs args
  | .call (some (some (k, _), none)) _ args => k == .local && WfEs args
  | .call (some (none, some (hid, _, hp))) _ args => WfEs args && exns.contains hid && WfP exns hp
  | .call (some (some (k, _), some (hid, _, hp))) _ args =>
      k == .local && WfEs args && exns.contains hid && WfP exns hp
  | .decCall _ sh _ args b => isOne sh && WfEs args && WfP exns b
  | .extCall _ a b c d => WfE a && WfE b && WfE c && WfE d
  | .raise id e => exns.contains id && WfE e
  | .return e => WfE e
  | _ => false

/-! ## Denotation -/

/-- What a call does with the callee's result, by the call's target. -/
def onRet (ns : List MlS) (vs : List W) : Option (Option (VarKind × MlS)) → W → PM σ SR
  | none, w => PM.pure (.retv w)
  | some none, _ => PM.pure (.norm vs)
  | some (some (_, x)), w => setL ns x vs w fun vs' => PM.pure (.norm vs')

noncomputable def den (C : Ctx) (Φ : MlS → List W → Option (PM σ W)) :
    List MlS → ProgHOL 64 → List W → PM σ SR
  | _, .skip, vs => PM.pure (.norm vs)
  | _, .break, vs => PM.pure (.brk vs)
  | _, .continue, vs => PM.pure (.cont vs)
  | _, .annot _ _, vs => PM.pure (.norm vs)
  | _, .tick, vs => PM.tick (PM.pure (.norm vs))
  | ns, .dec x _ e b, vs =>
      PM.ev (evalE C ns vs · e) fun v => PM.popS (unpush ns x vs) (den C Φ (x :: ns) b (v :: vs))
  | ns, .assign _ x e, vs =>
      PM.ev (evalE C ns vs · e) fun v => setL ns x vs v fun vs' => PM.pure (.norm vs')
  | ns, .store a e, vs =>
      PM.ev (evalE C ns vs · a) fun x => PM.ev (evalE C ns vs · e) fun v =>
        PM.upd (st64 C · x v) (PM.pure (.norm vs))
  | ns, .store32 a e, vs =>
      PM.ev (evalE C ns vs · a) fun x => PM.ev (evalE C ns vs · e) fun v =>
        PM.upd (st32 C · x v) (PM.pure (.norm vs))
  | ns, .storeByte a e, vs =>
      PM.ev (evalE C ns vs · a) fun x => PM.ev (evalE C ns vs · e) fun v =>
        PM.upd (st8 C · x v) (PM.pure (.norm vs))
  | ns, .seq p q, vs => PM.seqS (den C Φ ns p vs) (den C Φ ns q)
  | ns, .ite c p q, vs =>
      PM.ev (evalE C ns vs · c) fun w => if w = 0 then den C Φ ns q vs else den C Φ ns p vs
  | ns, .while c b, vs => PM.while (evalE C ns · · c) (den C Φ ns b) vs
  | ns, .call none f args, vs =>
      PM.ev (evalEs C ns vs · args) fun ws =>
        match Φ f ws with
        | none => PM.fault
        | some m => PM.call m (onRet ns vs none) PM.throw
  | ns, .call (some (tgt, none)) f args, vs =>
      PM.ev (evalEs C ns vs · args) fun ws =>
        match Φ f ws with
        | none => PM.fault
        | some m => PM.call m (onRet ns vs (some tgt)) PM.throw
  | ns, .call (some (tgt, some (hid, hvar, hp))) f args, vs =>
      PM.ev (evalEs C ns vs · args) fun ws =>
        match Φ f ws with
        | none => PM.fault
        | some m => PM.call m (onRet ns vs (some tgt)) fun id w =>
            if id = hid then setL ns hvar vs w (den C Φ ns hp) else PM.throw id w
  | ns, .decCall x _ f args b, vs =>
      PM.ev (evalEs C ns vs · args) fun ws =>
        match Φ f ws with
        | none => PM.fault
        | some m => PM.call m
            (fun w => PM.popS (unpush ns x vs) (den C Φ (x :: ns) b (w :: vs))) PM.throw
  | ns, .extCall f a b c d, vs =>
      PM.ev (evalE C ns vs · a) fun a1 => PM.ev (evalE C ns vs · b) fun l1 =>
      PM.ev (evalE C ns vs · c) fun a2 => PM.ev (evalE C ns vs · d) fun l2 =>
        PM.ffi C f a1 l1 a2 l2 (PM.pure (.norm vs))
  | ns, .raise id e, vs => PM.ev (evalE C ns vs · e) fun w => PM.throw id w
  | ns, .return e, vs => PM.ev (evalE C ns vs · e) fun w => PM.pure (.retv w)
  | _, _, _ => PM.fault

/-! ## Programs -/

/-- A program: functions by name, with parameter names and body (all shapes are one word). -/
abbrev Prog := List (MlS × List MlS × ProgHOL 64)

/-- The function `f` applied to `ws`, if it exists and takes that many arguments. -/
def arity (P : Prog) (f : MlS) (ws : List W) : Option (List MlS × ProgHOL 64) :=
  match P.lookup f with
  | some (ps, b) => if ps.Nodup ∧ ps.length = ws.length then some (ps, b) else none
  | none => none

/-- Meaning of the functions of `P` at level `n` (right for states of clock below `n`). -/
noncomputable def fn (C : Ctx) (P : Prog) : Nat → MlS → List W → Option (PM σ W)
  | 0, f, ws => (arity P f ws).map fun _ => PM.fault
  | n + 1, f, ws => (arity P f ws).map fun pb => PM.retS (den C (fn C P n) pb.1 pb.2 ws)

/-- Level-free meaning of the functions of `P`. -/
noncomputable def F (C : Ctx) (P : Prog) (f : MlS) (ws : List W) : Option (PM σ W) :=
  (arity P f ws).map fun pb => fun s => PM.retS (den C (fn C P s.clock) pb.1 pb.2 ws) s

end ConPanqueque.Lift
