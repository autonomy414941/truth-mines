module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Polarization
public import TruthMines.Core.Probability.VonMisesFisherBessel
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2GeodesicMidpointMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
import all TruthMines.Core.Probability.VonMisesFisherBessel
import all TruthMines.Core.MeasureTheory.GaugeTheory.SU2GeodesicMidpointMeasure

/-! # Exact mixed moments for the fundamental SU(2) character

The actual normalized Haar law on SU(2) is the uniform Euclidean
three-sphere law in the existing quaternion coordinates. Polarizing
the already established axial moment recurrence gives its mixed
linear moments in every degree. This is an analytical input for the
local spherical tensor contraction, not a bound on the full cut operator.
-/

@[expose] public section

noncomputable section
open Finset _root_.MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

private theorem polarization_power_real {m : ℕ} (a : Fin m → ℝ) :
    (∑ S ∈ (univ : Finset (Fin m)).powerset,(-1:ℝ)^(m-S.card)*
      (∑ j ∈ S,a j)^m) = (m.factorial:ℝ)*∏ j,a j := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have h := polarization_scalar (k:=m) (fun (_ : Fin m) j => (a j : ℂ))
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  rw [h]
  have hperm (σ : Equiv.Perm (Fin m)) : (∏ j,(a (σ j):ℂ)) = ∏ j,(a j:ℂ) :=
    Equiv.prod_comp (σ : Fin m ≃ Fin m) (fun j => (a j:ℂ))
  simp only [hperm,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S4" => Metric.sphere (0 : E4) 1

/-- The true mixed linear spherical moment, with the factorial cleared,
via polarization of the native uniform sphere axial moment. -/
theorem uniformSphere_four_mixed_projection (m : ℕ) (v : Fin m → E4) :
    (m.factorial:ℝ)*(∫ x : S4,∏ j,projection 4 (v j) x ∂uniformSphere E4) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset,(-1:ℝ)^(m-S.card)*
        (‖∑ j ∈ S,v j‖^m*axialMoment 4 m) := by
  classical
  have he (x : S4) : (m.factorial:ℝ)*(∏ j,projection 4 (v j) x) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset,(-1:ℝ)^(m-S.card)*
        (projection 4 (∑ j ∈ S,v j) x)^m := by
    have h := (polarization_power_real (fun j => projection 4 (v j) x)).symm
    simpa only [projection,sum_inner] using h
  rw [← integral_const_mul]
  calc
    _ = ∫ x : S4, ∑ S ∈ (univ : Finset (Fin m)).powerset,(-1:ℝ)^(m-S.card)*
        (projection 4 (∑ j ∈ S,v j) x)^m ∂uniformSphere E4 :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := by
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro S _
        rw [integral_const_mul,uniform_moment_direction]
      · intro S _
        exact (continuous_const.mul ((continuous_projection 4 (∑ j ∈ S,v j)).pow m)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

/-- The actual SU(2) Haar mixed projection moment, transported through
the already verified full quaternion-sphere law. -/
theorem sunHaar_two_mixed_projection (m : ℕ) (v : Fin m → E4) :
    (m.factorial:ℝ)*(∫ g : SUN 2,∏ j,projection 4 (v j) (su2SphereCoordinate g) ∂sunHaar 2) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset,(-1:ℝ)^(m-S.card)*
        (‖∑ j ∈ S,v j‖^m*axialMoment 4 m) := by
  have hc : Continuous (fun x : S4 => ∏ j,projection 4 (v j) x) :=
    continuous_finsetProd _ (fun j _ => continuous_projection 4 (v j))
  rw [← integral_map continuous_su2SphereCoordinate.measurable.aemeasurable hc.aestronglyMeasurable,
    sunHaar_two_map_sphereCoordinate]
  exact uniformSphere_four_mixed_projection m v

/-- Exact diagonal moments used by degree two, four and six
fundamental Haar contractions. -/
theorem axialMoment_four_two : axialMoment 4 2 = 1/4 := by
  have h := axialMoment_recurrence 4 0
  norm_num at h
  linarith

theorem axialMoment_four_four : axialMoment 4 4 = 1/8 := by
  have h := axialMoment_recurrence 4 2
  norm_num at h
  rw [axialMoment_four_two] at h
  linarith

theorem axialMoment_four_six : axialMoment 4 6 = 5/64 := by
  have h := axialMoment_recurrence 4 4
  norm_num at h
  rw [axialMoment_four_four] at h
  linarith

/-- Fundamental relative character is twice the true quaternion inner
product, with the same orientation and inverse as the Haar projector. -/
theorem relative_fundamental_trace (g h : SUN 2) :
    (g*h⁻¹).val.trace.re = 2*inner ℝ (su2SphereCoordinate g).val (su2SphereCoordinate h).val := by
  have hi : (h⁻¹).val = h.valᴴ := by
    change (star h).val = h.valᴴ
    simp [Matrix.star_eq_conjTranspose]
  have he : (g*h⁻¹).val = quatMat (quatOfMat g.val) * (quatMat (quatOfMat h.val))ᴴ := by
    change g.val*(h⁻¹).val = _
    rw [hi,quatMat_quatOfMat_su2 g,quatMat_quatOfMat_su2 h]
  rw [he]
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_four,su2SphereCoordinate_apply,quatMat,quatOfMat]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
