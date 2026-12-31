Compact certificates of `Nat.div` and `Nat.mod`: the statements are con-leche's (ConLeche/PinGen/Certs.lean, `divRecCert`
and `modRecCert`), the proofs are ours and a tenth of the size.  Two versions: `Short_new.lean` for toolchains where
`Decidable` has the constructor `intro` (v4.35 and later), `Short_old.lean.txt`
for v4.33 and v4.34 (`lake build` compiles the first; this repository's Lean cannot compile the second).

To make the pin files again:

    (echo 'import Lean'; cat Short_new.lean Export.lean.txt) > Exp_new.lean    # the same with Short_old.lean.txt
    mkdir new old; cd new; lean +v4.38.0-rc1 ../Exp_new.lean                   # old: v4.34.0-rc2
    python3 ../pin_splice.py PINS new old > spliced.ndjson
    python3 ../pin_subset.py spliced.ndjson 0,1,2,3,4,5,6,7,8,9,10 > pins.ndjson
    python3 ../pin_subset.py pins.ndjson 0,1 > pins-divmod.ndjson
    python3 ../pin_subset.py pins.ndjson 0,1,8,9,10 > pins-divmodstr.ndjson

Nothing here is trusted: the program checks every certificate it uses against the statement.
