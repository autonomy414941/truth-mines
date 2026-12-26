module

public import TruthMines.Results.EuclideanRamseySimplices.Statement
import TruthMines.Results.EuclideanRamseySimplices.MainBounds

/-!
# Solution for Higher-Dimensional Euclidean Ramsey Simplex-Avoiding Sets
-/

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

public theorem euclideanRamseySimplex8Dk4Bound791Div5000 :
    Claim.euclideanRamseySimplex8Dk4Bound791Div5000 :=
  unitSimplexSupremeDensity_8D_k4_le

public theorem measurableSimplexChromatic8Dk4AtLeast7 :
    Claim.measurableSimplexChromatic8Dk4AtLeast7 :=
  measurableSimplexChromaticNumber_8D_k4_ge_7

public theorem euclideanRamseySimplex8Dk5Bound2553Div10000 :
    Claim.euclideanRamseySimplex8Dk5Bound2553Div10000 :=
  unitSimplexSupremeDensity_8D_k5_le

public theorem euclideanRamseySimplex8Dk6Bound141Div400 :
    Claim.euclideanRamseySimplex8Dk6Bound141Div400 :=
  unitSimplexSupremeDensity_8D_k6_le

public theorem euclideanRamseySimplex8Dk7Bound241Div500 :
    Claim.euclideanRamseySimplex8Dk7Bound241Div500 :=
  unitSimplexSupremeDensity_8D_k7_le

public theorem measurableSimplexChromatic8Dk7AtLeast3 :
    Claim.measurableSimplexChromatic8Dk7AtLeast3 :=
  measurableSimplexChromaticNumber_8D_k7_ge_3

public theorem euclideanRamseySimplex8Dk8Bound6601Div10000 :
    Claim.euclideanRamseySimplex8Dk8Bound6601Div10000 :=
  unitSimplexSupremeDensity_8D_k8_le

public theorem euclideanRamseySimplex8Dk9Bound4029Div5000 :
    Claim.euclideanRamseySimplex8Dk9Bound4029Div5000 :=
  unitSimplexSupremeDensity_8D_k9_le

public theorem euclideanRamseySimplex24Dk5Bound2579Div100000 :
    Claim.euclideanRamseySimplex24Dk5Bound2579Div100000 :=
  unitSimplexSupremeDensity_24D_k5_le

public theorem measurableSimplexChromatic24Dk5AtLeast39 :
    Claim.measurableSimplexChromatic24Dk5AtLeast39 :=
  measurableSimplexChromaticNumber_24D_k5_ge_39

public theorem euclideanRamseySimplex24Dk6Bound457Div10000 :
    Claim.euclideanRamseySimplex24Dk6Bound457Div10000 :=
  unitSimplexSupremeDensity_24D_k6_le

public theorem measurableSimplexChromatic24Dk6AtLeast22 :
    Claim.measurableSimplexChromatic24Dk6AtLeast22 :=
  measurableSimplexChromaticNumber_24D_k6_ge_22

end TruthMines.Results.EuclideanRamseySimplices
