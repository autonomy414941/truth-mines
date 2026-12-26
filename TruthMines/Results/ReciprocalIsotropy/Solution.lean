module

public import TruthMines.Results.ReciprocalIsotropy.Statement
import TruthMines.Results.ReciprocalIsotropy.Angular
import TruthMines.Results.ReciprocalIsotropy.Sharpness

/-!
# Best constant in two-sided weighted strong polarization

The threshold is one for unit normals with positive weights of total
mass one. Measure the departures on its two sides at critical directions
of the weighted logarithmic product. What is the largest universal
multiple of the planar energy defect guaranteed by their product?
-/

open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.ReciprocalIsotropy

open TruthMines.ReciprocalIsotropy

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def examplePair : Arrangement Bool Plane where
  v := fun i => if i then !₂[1, 0] else !₂[3/5, 4/5]
  unit := by
    intro i
    cases i <;> norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  distinct := by
    intro i j h r he
    have h₀ := congrArg (fun z : Plane => z 0) he
    have h₁ := congrArg (fun z : Plane => z 1) he
    cases i <;> cases j
    · exact h rfl
    · norm_num at h₁
    · norm_num at h₀ h₁
      linarith
    · exact h rfl
  w := fun _ => 1/2
  pos := fun _ => by norm_num
  mass := by norm_num

public theorem strong_polarization.{u, v} : Claim.strong_polarization.{u, v} := by
  intro _ _ _ _ _ A _ _
  exact A.strong_polarization

public theorem strong_deficit.{u, v} : Claim.strong_deficit.{u, v} := by
  intro _ _ _ _ _ A _ _ _ hm hw
  exact A.strong_deficit hm hw

public theorem strong_equality.{u, v} : Claim.strong_equality.{u, v} := by
  intro _ _ _ _ _ A _ _
  exact A.strong_equality

public theorem sharp_two.{u} : Claim.sharp_two.{u} := by
  intro _ _ _ A hg _ _ hx hy hx' hy'
  exact A.sharp_two hg hx hy hx' hy'

public theorem sharpCriticalPolarization_proved : Claim.sharpCriticalPolarization_proved := by
  constructor
  · intro ι E _ _ _ _ _ A
    exact A.strong_polarization
  · intro c hc
    obtain ⟨x, y, hx, hy, hx', hy', he⟩ := hc Bool Plane examplePair
    have hg : ⟪examplePair.v true, examplePair.v false⟫ ≠ 0 := by
      norm_num [examplePair, PiLp.inner_apply, Fin.sum_univ_two]
    obtain ⟨hpos, heq⟩ := examplePair.sharp_two hg hx hy hx' hy'
    exact le_of_mul_le_mul_right (he.trans_eq heq) hpos

public theorem gaussian_variance.{u, v} : Claim.gaussian_variance.{u, v} :=
  @Arrangement.gaussian_variance

public theorem surface_variance.{u, v} : Claim.surface_variance.{u, v} :=
  @Arrangement.surface_variance

public theorem weighted_stability.{u, v} : Claim.weighted_stability.{u, v} := by
  intro _ _ _ _ _ _ _ _ A _ _ hμ _ hm hw n
  exact A.weighted_stability hμ hm hw n

public theorem reciprocal_stability.{u, v} : Claim.reciprocal_stability.{u, v} := by
  intro _ _ _ _ _ _ _ _ A _ _ hμ _ hm hw
  exact A.reciprocal_stability hμ hm hw

public theorem matrix_polarization.{u, v} : Claim.matrix_polarization.{u, v} := by
  intro _ _ _ _ _ A Q _ _ _ _ _ hμ hQ _ hu _ hf _ hJ hp hc h₁ h₂
  exact A.matrix_polarization Q hμ hQ hu hf hJ hp hc h₁ h₂

public theorem polarization.{u, v} : Claim.polarization.{u, v} := by
  intro _ _ _ _ _ A _ _ _ _ _ hμ _ hu _ hf hc h₁ h₂
  exact A.polarization hμ hu hf hc h₁ h₂

end TruthMines.Results.ReciprocalIsotropy
