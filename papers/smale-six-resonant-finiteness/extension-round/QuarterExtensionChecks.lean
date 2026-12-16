import Init.Omega

/- Integer arithmetic checks supplement the manuscript; no claim about
   machine formalization of the geometric reductions or the SMT rows. -/

namespace QuarterExtensionChecks

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def ordRange : List Int := [-5,-4,-3,-2,-1,0,1,2,3,4,5]

def ordinaryWeightSolutions : List (Int × Int × Int) :=
  ordRange.flatMap fun a =>
    ordRange.flatMap fun b =>
      (ordRange.filter fun c => a + 6*b + 35*c == 0).map fun c => (a,b,c)

theorem weakValuationOrdinaryPossibilities :
  ordinaryWeightSolutions = [(-5,-5,1),(0,0,0),(5,5,-1)] := by
  decide

theorem weakValuationDepthGaps :
  (1 : Int) > 0 ∧ (6 : Int) > 5 ∧ (35 : Int) > 4*(1+6)+6 := by
  decide

theorem noPositiveHeavyStressCorner
  (h l d : Int) (hh : h>0) (hd : d>0) (gap : l-h>=3*d)
  (cases : (l>2*h ∧ l=3*d) ∨ (l<2*h ∧ 2*(l-h)=3*d) ∨
           (l=2*h ∧ l<=3*d)) : False := by
  omega

-- (1+3*sqrt(3))^2=28+6*sqrt(3)<40<120.
theorem quarterCornerEnergyMargin : (28 : Int)+6*2<120 := by decide
-- (sqrt(3)/2 * 11/10)^2 > (1/4)^2.
theorem negativeCubeRayMargin : (3 : Int)*121*16>400 := by decide

end QuarterExtensionChecks
#print axioms QuarterExtensionChecks.weakValuationOrdinaryPossibilities
#print axioms QuarterExtensionChecks.noPositiveHeavyStressCorner
#print axioms QuarterExtensionChecks.negativeCubeRayMargin
