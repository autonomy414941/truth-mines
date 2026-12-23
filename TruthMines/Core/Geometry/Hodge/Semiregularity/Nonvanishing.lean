module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Lefschetz
public import TruthMines.Core.Geometry.Hodge.Semiregularity.ScalarCurvature

/-!
# Hard Lefschetz and the first positive semiregularity component

On a compact complex torus of dimension at least three, use the flat
Kähler form as scalar curvature. The first positive component detects
every nonzero invariant (0,2) form in the full smooth complex.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms TorusHodgeRiemann
open TorusLefschetz TorusLefschetzWedge TorusDolbeaultSymbols
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ}

private theorem wedge_one (ξ : E →L[ℝ] ℂ) (z : Alt k E) (v : Fin (k+1) → E) :
    wedgeCovector (leftWedge ξ unitCov) z (v ∘ finCongr (Nat.add_comm 1 k)) =
      leftWedge ξ z v := by
  rw [wedgeCovector_one_eval, leftWedge_apply]
  simp only [leftWedge_unit, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

private theorem wedge_pair (ξ η : E →L[ℝ] ℂ) (z : Alt 2 E) :
    wedgeCovector (leftWedge ξ (leftWedge η unitCov)) z =
      leftWedge ξ (leftWedge η z) := by
  have h1 : wedgeCovector (leftWedge ξ unitCov) (leftWedge η unitCov) =
      leftWedge ξ (leftWedge η unitCov) :=
    ContinuousAlternatingMap.ext (wedge_one _ _)
  have h2 : wedgeCovector (leftWedge η unitCov) z = leftWedge η z :=
    ContinuousAlternatingMap.ext (wedge_one _ _)
  rw [← h1]
  apply ContinuousAlternatingMap.ext
  intro v
  refine (wedgeCovector_assoc_eval (leftWedge ξ unitCov)
    (leftWedge η unitCov) z v).trans ?_
  rw [h2]
  exact wedge_one ξ (leftWedge η z) v

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (B : Module.Basis (Fin n) ℂ E)

/-- The intrinsic wedge in the smooth ring agrees with the paired
raising operator used by the torus Hard Lefschetz theorem. -/
theorem wedge_flatOmega (z : Alt 2 E) :
    wedgeCovector (flatOmega B) z =
      wedgePairsCovector (leftCoordinate B) (rightCoordinate B) 2 z := by
  let f : Alt 2 E →+ Alt 4 E := {
    toFun := (wedgeCovector · z)
    map_zero' := by
      have h := wedgeCovector_add_left (0 : Alt 2 E) 0 z
      rw [add_zero] at h
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    map_add' := fun _ _ => wedgeCovector_add_left _ _ z }
  change f (flatOmega B) = _
  simp only [flatOmega, wedgePairsCovector, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, leftWedgeCLM_apply, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => wedge_pair _ _ _)

theorem wedge_flatOmega_ne_zero (hn : 3 ≤ n) {z : Alt 2 E} (hz : z ≠ 0) :
    wedgeCovector (flatOmega B) z ≠ 0 := by
  intro h
  rw [wedge_flatOmega] at h
  have H (r : ℕ) : iterCov B 2 (r+1) z = 0 := by
    induction r with
    | zero => exact h
    | succ r ih =>
      rw [iterCov, LinearMap.comp_apply, ih, map_zero]
  apply hz
  apply (iterCov_bijective B 2 (by omega)).injective
  rw [map_zero, show n-2 = n-3+1 by omega]
  exact H _

private def conjugateCoordinate (i : Fin n) : E →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((B.coord i).restrictScalars ℝ).toContinuousLinearMap

private theorem coordinate_apply (i : Fin n) (v : E) :
    conjugateCoordinate B i v = star (B.repr v i) := rfl

private theorem anti_coordinate (i : Fin n) :
    K (leftWedge (conjugateCoordinate B i) unitCov) =
      weight 1 0 • leftWedge (conjugateCoordinate B i) unitCov := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [K_apply, Fin.sum_univ_one, leftWedge_unit, Function.update_self,
    ContinuousAlternatingMap.smul_apply, leftWedge_unit]
  simp [coordinate_apply, TorusHodge.Slots.J_apply, weight, smul_eq_mul, mul_comm]

private theorem pair_nonzero (i j : Fin n) (hij : i ≠ j) :
    wedgeCovector (leftWedge (conjugateCoordinate B i) unitCov)
      (leftWedge (conjugateCoordinate B j) unitCov) ≠ 0 := by
  let ξ := conjugateCoordinate B i
  let η := conjugateCoordinate B j
  have heq : wedgeCovector (leftWedge ξ unitCov) (leftWedge η unitCov) =
      leftWedge ξ (leftWedge η unitCov) :=
    ContinuousAlternatingMap.ext (wedge_one ξ _)
  change wedgeCovector (leftWedge ξ unitCov) (leftWedge η unitCov) ≠ 0
  rw [heq]
  intro h
  have he := congrArg (fun a : Alt 2 E => a ![B i, B j]) h
  change leftWedge ξ (leftWedge η unitCov) ![B i, B j] = 0 at he
  rw [leftWedge_pair_unit] at he
  simp [ξ, η, coordinate_apply, hij, Ne.symm hij] at he

set_option maxHeartbeats 420000 in
include B in
theorem exists_anti_pair (hn : 2 ≤ n) :
    ∃ a b : Alt 1 E, K (wedgeCovector a b) = weight 2 0 • wedgeCovector a b ∧
      wedgeCovector a b ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let ξ := conjugateCoordinate B i
  let η := conjugateCoordinate B j
  have he := Filtered.wedge_eigen (k := 1) (l := 1) (p := 0) (q := 0)
    (anti_coordinate B i) (anti_coordinate B j)
  exact ⟨leftWedge ξ unitCov,leftWedge η unitCov, he, pair_nonzero B i j hij⟩

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem detects_invariant (hn : 3 ≤ n) {z : Alt 2 E}
    (hz : K z = weight 2 0 • z) (hne : z ≠ 0) :
    (scalarPair L (flatOmega_type11 B)).sigma 1
      ((scalarPair L (flatOmega_type11 B)).lieQuotient.toH 2
        (twoCycle L (flatOmega_type11 B) z)) ≠ 0 :=
  sigma_one_ne_zero L (flatOmega_type11 B) hz (wedge_flatOmega_ne_zero B hn hne)

/-- Both the curvature and the first positive semiregularity map
are genuinely nonzero on these compact complex tori. -/
theorem nonvanishing (hn : 3 ≤ n) :
    (scalarPair L (flatOmega_type11 B)).F ≠ 0 ∧ (scalarPair L (flatOmega_type11 B)).sigma 1 ≠ 0 := by
  obtain ⟨a, b, hz, hne⟩ := exists_anti_pair B (by omega)
  let z := wedgeCovector a b
  have h := detects_invariant B L hn hz hne
  constructor
  · intro hF
    apply h
    rw [Pair.sigma_apply]
    have h0 : (scalarPair L (flatOmega_type11 B)).powerOnCycles 1
        (twoCycle L (flatOmega_type11 B) z) = 0 := by
      apply Subtype.ext
      change (scalarPair L (flatOmega_type11 B)).F ^ 1 * _ = 0
      rw [hF, pow_one, zero_mul]
    rw [h0, map_zero, smul_zero]
  · intro h0
    exact h (by rw [h0]; rfl)

end TruthMines.Core.Geometry.Hodge.Semiregularity.Torus
