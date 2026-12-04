import CaseFourFormula

/-- Write the formula used by the Lean theorem in the archived DIMACS order. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected a DIMACS output path")
  let f := CaseFour.CNF.dimacs
  let stream ← IO.FS.Handle.mk path .write
  stream.putStrLn s!"p cnf 11159 {f.length}"
  for c in f do
    let literals := c.map fun (n,b) => (if b then "" else "-") ++ toString n
    stream.putStrLn (String.intercalate " " (literals ++ ["0"]))
