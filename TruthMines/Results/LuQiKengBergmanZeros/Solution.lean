module

public import TruthMines.Results.LuQiKengBergmanZeros.Statement
import TruthMines.Results.LuQiKengBergmanZeros.Main

set_option autoImplicit false

namespace TruthMines.Results.LuQiKengBergmanZeros

open TruthMines.LuQiKengBergmanZeros

public theorem boasProblem5ConvexBergmanZero : Claim.boasProblem5ConvexBergmanZero :=
  boas_problem_5

public theorem luQiKengConvexFamilyZeros : Claim.luQiKengConvexFamilyZeros :=
  boasDomain_bergmanKernel_zero_family

public theorem stronglyConvexRealAnalyticBergmanZero :
    Claim.stronglyConvexRealAnalyticBergmanZero :=
  strongly_convex_real_analytic_boas_problem_5

public theorem luQiKengStronglyConvexFamilyZeros : Claim.luQiKengStronglyConvexFamilyZeros :=
  boasSmoothDomain_bergmanKernel_zero_family

end TruthMines.Results.LuQiKengBergmanZeros
