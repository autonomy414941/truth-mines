module

public import TruthMines.Results.TutteFiveFlowUnitVectors.Statement
import TruthMines.Results.TutteFiveFlowUnitVectors.SixFlowAndModularSeparation

/-!
# Solutions for Unit-Sphere Flow Obstructions, Modular/Integer Separation, and Dyadic Conservation Laws
-/

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

public theorem exists_finite_sphereSubset_no_six_flow :
    Claim.exists_finite_sphereSubset_no_six_flow :=
  exists_finite_sphereSubset_no_six_flow_proof

public theorem not_ulyanovSphereModularIntegerSixFlowEquivalenceQuestion :
    Claim.not_ulyanovSphereModularIntegerSixFlowEquivalenceQuestion := by
  intro hall
  rcases exists_finite_sphereSubset_modFlow_six_without_intFlow_six_proof with
    ⟨X, hfin, hsphere, hneg, hmod6, hnot6, _⟩
  exact hnot6 (hall X hfin hsphere hneg hmod6)

public theorem exists_finite_sphereSubset_modFlow_six_without_intFlow_six :
    Claim.exists_finite_sphereSubset_modFlow_six_without_intFlow_six :=
  exists_finite_sphereSubset_modFlow_six_without_intFlow_six_proof

public theorem not_hasGlobalSphereIntFlow_of_le_six :
    Claim.not_hasGlobalSphereIntFlow_of_le_six :=
  fun hk => not_hasGlobalSphereIntFlow_of_le_six_proof hk

public theorem hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow :
    Claim.hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow :=
  fun {_ _ _ _ _ _} hcub {_} hneg hφ {_} hq => hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow_proof hcub hneg hφ hq

public theorem dyadic_latitude_sign_balance_bounds :
    Claim.dyadic_latitude_sign_balance_bounds :=
  fun {_} hq {_} hb m φ => dyadic_latitude_sign_balance_bounds_proof hq hb m φ

end TruthMines.Results.TutteFiveFlowUnitVectors
