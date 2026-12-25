import ConPanqueque.NM.L2.Store
import ConPanqueque.NM.L2.Inj
import ConPanqueque.NM.L2.Eval
import ConPanqueque.NM.L2.Subst
import ConPanqueque.NM.L2.Beta
import ConPanqueque.NM.L2.Zeta
import ConPanqueque.NM.L2.Cov
import ConPanqueque.NM.L2.SubstCov
import ConPanqueque.NM.L2.TyKey
import ConPanqueque.NM.L2.Tab
import ConPanqueque.NM.L2.TyTab
import ConPanqueque.NM.L2.Whnf
import ConPanqueque.NM.L2.Env
import ConPanqueque.NM.L2.Core
import ConPanqueque.NM.L2.Lit
import ConPanqueque.NM.L2.Infer
import ConPanqueque.NM.L2.Ensure
import ConPanqueque.NM.L2.Binder
import ConPanqueque.NM.L2.Check
import ConPanqueque.NM.L2.Walk
import ConPanqueque.NM.L2.Knot
import ConPanqueque.NM.L2.Conv
import ConPanqueque.NM.L2.Lazy
import ConPanqueque.NM.L2.Spine
import ConPanqueque.NM.L2.ConvU
import ConPanqueque.NM.L2.More
import ConPanqueque.NM.L2.Seta
import ConPanqueque.NM.L2.UnitLike
import ConPanqueque.NM.L2.Iota
import ConPanqueque.NM.L2.Prep
import ConPanqueque.NM.L2.Pack
import ConPanqueque.NM.L2.Same
import ConPanqueque.NM.L2.LitList
import ConPanqueque.NM.L2.IsProof
import ConPanqueque.NM.L2.FastClass
import ConPanqueque.NM.L2.Case3
import ConPanqueque.NM.L2.ProjArm
import ConPanqueque.NM.L2.Guard
import ConPanqueque.NM.L2.IoVal
import ConPanqueque.NM.L2.AppV
import ConPanqueque.NM.L2.ProjLit
import ConPanqueque.NM.L2.CvArm
import ConPanqueque.NM.L2.Bound
import ConPanqueque.NM.L2.Record
import ConPanqueque.NM.L2.PTab
import ConPanqueque.NM.L2.Refine
import ConPanqueque.NM.L2.RepV
import ConPanqueque.NM.L2.RepF
import ConPanqueque.NM.L2.FTrim
import ConPanqueque.NM.L2.RepC
import ConPanqueque.NM.L2.RepN
import ConPanqueque.NM.L2.RepS

/-!
# NM/L2: the flat twin of the new machine (layer L2)

Design and status: `docs/new-machine/L2-ARCH.md`.
-/
