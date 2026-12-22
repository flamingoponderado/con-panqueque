import ConPanqueque.Code.Map

namespace ConPanqueque.Code

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The pool's functions (the install, a position's work, the walk) are in the concrete table. -/
theorem pool_ok (C : ConPanqueque.T.Ctx) (hC : C.code = codeMap (codeEntries C))
    (hL : ConPanqueque.T.Decl.LitsPinned C.fe C.pins) :
    ConPanqueque.T.Decl.JobsCodes C := by
  code_auto

end ConPanqueque.Code
