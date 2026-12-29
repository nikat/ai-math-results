import HeapBounds.Mass

/-! Evaluate precisely the Boolean used by fromTests, without importing
any numerical equalities as theorems. This is slower than GridReplay. -/

def main : IO Unit := do
  unless HeapBounds.Truncation.Routing.Sparse.allTests do
    throw (IO.userError "A routing deficit failed")
  IO.println "All five sparse mass tests passed."
