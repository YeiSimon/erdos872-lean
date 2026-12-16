module

public import Erdos872R177.AnalyticInputs
public import Erdos872R177.Asymptotic
public import Erdos872R177.Bridge
public import Erdos872R177.ConeOrder
public import Erdos872R177.ConeProjection
public import Erdos872R177.ConcreteSweep
public import Erdos872R177.DenseFactorization
public import Erdos872R177.DensityRecursion
public import Erdos872R177.GameStrategies
public import Erdos872R177.MinimalRoots
public import Erdos872R177.ParameterLimit
public import Erdos872R177.SweepAccounting
public import Erdos872R177.TailSup
public import Erdos872R177.UsefulTags

/-! # R177 verification aggregate and unconditional endpoint -/

@[expose] public section

open Filter

namespace Erdos872

/-- The minimax length of the original divisor-antichain game is sublinear. -/
theorem main :
    Tendsto (originalRatio Erdos872R177.L) atTop (nhds 0) :=
  Erdos872R177.main_of_concreteSweepFamily
    Erdos872R177.concreteSweepFamily

end Erdos872
