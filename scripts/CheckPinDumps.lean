import ConLeche.Kernel.NatOpPins
import ConLeche.Frontend.ExportC
import ConPanqueque.Prelude.Pins

/-! # The pin text decodes to con-leche's pin sets (a test, not a proof)

Parses `pins/pins.ndjson` with con-leche's own parser, decodes it with `decodePins` and compares the
result with con-leche's `natOpPinSets`, field by field.  Nothing in the proofs depends on this: they
hold at whatever pin list the text decodes to.  Run from the repository root:
    lake env lean --load-dynlib=deps/con-leche/.lake/build/lib/libcon_x2dleche_ConLecheNative.so \
      --run scripts/CheckPinDumps.lean [FILE]
A partial file (`pins/pins.ndjson.k`) differs at the operations it leaves out. -/

open ConLeche ConLeche.Frontend ConPanqueque.Prelude

/-- Every term field by name (type pins as terms, their names compared separately). -/
def fields (p : NatOpPinSet) : List (String × List Expr × List Name) :=
  let tp (s : String) (l : List (Name × Expr)) := (s, l.map (·.2), l.map (·.1))
  [("divPin", [p.divPin], []), ("modPin", [p.modPin], []), ("gcdPin", [p.gcdPin], []),
   ("landPin", [p.landPin], []), ("lorPin", [p.lorPin], []), ("xorPin", [p.xorPin], []),
   ("shiftLeftPin", [p.shiftLeftPin], []), ("shiftRightPin", [p.shiftRightPin], []),
   ("stringPin", [p.stringPin], []), ("ofListPin", [p.ofListPin], []),
   ("divProofs", p.divProofs, []), ("modProofs", p.modProofs, []), ("gcdProofs", p.gcdProofs, []),
   ("landProofs", p.landProofs, []), ("lorProofs", p.lorProofs, []), ("xorProofs", p.xorProofs, []),
   ("shiftLeftProofs", p.shiftLeftProofs, []), ("shiftRightProofs", p.shiftRightProofs, []),
   ("stringProofs", p.stringProofs, []), ("ofListProofs", p.ofListProofs, []),
   ("charOfNatProofs", p.charOfNatProofs, []),
   tp "divTypePins" p.divTypePins, tp "modTypePins" p.modTypePins, tp "gcdTypePins" p.gcdTypePins,
   tp "landTypePins" p.landTypePins, tp "lorTypePins" p.lorTypePins, tp "xorTypePins" p.xorTypePins,
   tp "shiftLeftTypePins" p.shiftLeftTypePins, tp "shiftRightTypePins" p.shiftRightTypePins,
   tp "stringTypePins" p.stringTypePins, tp "ofListTypePins" p.ofListTypePins,
   tp "charOfNatTypePins" p.charOfNatTypePins]

def main (args : List String) : IO UInt32 := do
  let text ← IO.FS.readBinFile (args.headD "pins/pins.ndjson")
  let .ok r := parseBytes text | IO.eprintln "the pin text does not parse"; return 1
  let some ps := decodePins r.decls.toList | IO.eprintln "the pin text does not decode"; return 1
  unless ps.map (·.toolchain) == natOpPinSets.map (·.toolchain) do
    IO.eprintln s!"toolchains differ: {ps.map (·.toolchain)}"; return 1
  let mut bad := 0
  for (p, q) in ps.zip natOpPinSets do
    for ((s, es, ns), (_, es', ns')) in (fields p).zip (fields q) do
      unless es == es' && ns == ns' do
        IO.eprintln s!"{q.toolchain}: {s} differs"; bad := bad + 1
  if bad == 0 then
    IO.println s!"{ps.length} pin sets, equal to natOpPinSets"; return 0
  else return 1
