import ConPanqueque.Lift.Checker.McConst

/-! The parts of the recursor case of `m_run`. -/

namespace ConPanqueque.Lift.Stores
open ConPanqueque.Lift

-- `[f, ap, mi, k, na, sp, r, tr, base, hk, n, e]`
cut_def mRecBody := constRec at k k a k m
cut_def recMaj := mRecBody at m
cut_def recGo := mRecBody at k m a
cut_def recCnt := recGo at m m
cut_def recKeep := recGo at m k b
cut_def recKB := recKeep at r k m
cut_def recK1 := recKB at m
cut_def recK2 := recKB at k m
cut_def recK3 := recKB at k k m
cut_def recK4 := recKB at k k k
cut_def recIota := mRecBody at k k

end ConPanqueque.Lift.Stores
