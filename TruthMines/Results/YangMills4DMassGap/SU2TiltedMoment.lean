/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SU2BesselFreeEnergy
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.DirectionalLaw

/-!
# Scalar first matrix moment of the actual SU(2) tilt

The native quaternion-coordinate vMF equality provides the four real
matrix-entry means, including the same mean for the inverted link.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset Set
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.Analysis.ModifiedBessel

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "S₃" => Metric.sphere (0:E₄) 1

def linkTilt (s : ℝ) : Measure (SUN 2) := su2VmfMeasure s 1

instance (s : ℝ) : IsProbabilityMeasure (linkTilt s) := by unfold linkTilt; infer_instance

private theorem coordMean {s : ℝ} (hs : 0<s) (i : Fin 4) :
    (∫ U,(su2SphereCoordinate U).1 i ∂linkTilt s) =
      resultant 4 s * (su2SphereCoordinate (1:SUN 2)).1 i := by
  let V := (su2SphereCoordinate (1:SUN 2)).1
  let A := EuclideanSpace.basisFun (Fin 4) ℝ i
  have hV : ‖V‖=1 := sphere_norm 4 _
  have hp : projection 4 A = (fun x : S₃ => x.1 i) :=
    funext fun x => EuclideanSpace.basisFun_inner (Fin 4) ℝ x.1 i
  have ha : inner ℝ V A = V i := EuclideanSpace.inner_basisFun_real (Fin 4) V i
  have hm := (mean_variance 4 V A hV hs).1
  rw [hp,ha] at hm
  rw [← su2_vmf_map_sphereCoordinate s (1:SUN 2)] at hm
  have hc : Continuous (fun x : S₃ => x.1 i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  rw [integral_map continuous_su2SphereCoordinate.aemeasurable hc.aestronglyMeasurable] at hm
  exact hm

theorem continuous_entry (i j : Fin 2) : Continuous (fun U : SUN 2 => U.val i j) :=
  continuous_subtype_val.matrix_elem i j

theorem integral_entry_linkTilt {s : ℝ} (hs : 0<s) (i j : Fin 2) :
    (∫ U,U.val i j ∂linkTilt s) = (resultant 4 s:ℂ)*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have hR := coordMean hs 0
  have hB := coordMean hs 1
  have hC := coordMean hs 2
  have hI := coordMean hs 3
  simp [su2SphereCoordinate_apply] at hR hB hC hI
  have hent : ∀ i j : Fin 2, Integrable (fun U : SUN 2 => U.val i j) (linkTilt s) :=
    fun i j => (continuous_entry i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre (i j : Fin 2) : (∫ U,U.val i j ∂linkTilt s).re =
      ∫ U,(U.val i j).re ∂linkTilt s := (integral_re (hent i j)).symm
  have him (i j : Fin 2) : (∫ U,U.val i j ∂linkTilt s).im =
      ∫ U,(U.val i j).im ∂linkTilt s := (integral_im (hent i j)).symm
  have h11 (U : SUN 2) := (su2_entries_conj U).1
  have h10 (U : SUN 2) := (su2_entries_conj U).2
  have h00 : (∫ U,(U : SUN 2).val 0 0 ∂linkTilt s) = (resultant 4 s:ℂ)*(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    apply Complex.ext
    · rw [hre,hR]; simp
    · rw [him,hI]; simp
  have h01 : (∫ U,(U : SUN 2).val 0 1 ∂linkTilt s) = (resultant 4 s:ℂ)*(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    apply Complex.ext
    · rw [hre,hC]; simp
    · rw [him,hB]; simp
  have h01r : (∫ U,((U : SUN 2).val 1 0).re ∂linkTilt s) = 0 := by
    simp_rw [h10,Complex.neg_re,Complex.star_def,Complex.conj_re]
    rw [integral_neg,hC,neg_zero]
  have h01i : (∫ U,((U : SUN 2).val 1 0).im ∂linkTilt s) = 0 := by
    simp_rw [h10,Complex.neg_im,Complex.star_def,Complex.conj_im,neg_neg]
    exact hB
  have h10' : (∫ U,(U : SUN 2).val 1 0 ∂linkTilt s) = (resultant 4 s:ℂ)*(1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
    apply Complex.ext
    · rw [hre,h01r]; simp
    · rw [him,h01i]; simp
  have h11r : (∫ U,((U : SUN 2).val 1 1).re ∂linkTilt s) = resultant 4 s := by
    simpa only [h11,Complex.star_def,Complex.conj_re] using hR
  have h11i : (∫ U,((U : SUN 2).val 1 1).im ∂linkTilt s) = 0 := by
    simp_rw [h11,Complex.star_def,Complex.conj_im]
    rw [integral_neg,hI,neg_zero]
  have h11' : (∫ U,(U : SUN 2).val 1 1 ∂linkTilt s) = (resultant 4 s:ℂ)*(1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    apply Complex.ext
    · rw [hre,h11r]; simp
    · rw [him,h11i]; simp
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10'
  · exact h11'

theorem integral_inverse_entry_linkTilt {s : ℝ} (hs : 0<s) (i j : Fin 2) :
    (∫ U,(U⁻¹).val i j ∂linkTilt s) = (resultant 4 s:ℂ)*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have he (U : SUN 2) : (U⁻¹).val i j = star (U.val j i) := rfl
  simp_rw [he,Complex.star_def]
  rw [integral_conj,integral_entry_linkTilt hs]
  by_cases hij : i=j
  · subst j; simp
  · simp [hij,Ne.symm hij]

theorem integral_halfTrace_linkTilt {s : ℝ} (hs : 0<s) :
    (∫ U,halfTrace U ∂linkTilt s) = resultant 4 s := by
  have h00 : (∫ U,((U : SUN 2).val 0 0).re ∂linkTilt s) = resultant 4 s := by
    simpa [su2SphereCoordinate_apply] using coordMean hs 0
  have h11 : (∫ U,((U : SUN 2).val 1 1).re ∂linkTilt s) = resultant 4 s := by
    have h (U : SUN 2) := (su2_entries_conj U).1
    simp_rw [h,Complex.star_def,Complex.conj_re]
    exact h00
  unfold halfTrace
  simp_rw [Matrix.trace_fin_two,Complex.add_re]
  have hInt (i : Fin 2) : Integrable (fun U : SUN 2 => (U.val i i).re) (linkTilt s) :=
    (Complex.continuous_re.comp (continuous_entry i i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_div,integral_add (hInt 0) (hInt 1),h00,h11]
  ring

theorem resultant_four_mem_unit {s : ℝ} (hs : 0<s) :
    0 ≤ resultant 4 s ∧ resultant 4 s ≤ 1 := by
  constructor
  · rw [resultant_eq_modifiedBesselI_ratio 4 (by decide) hs]
    exact div_nonneg (modifiedBesselIReal_pos (by norm_num) hs).le
      (modifiedBesselIReal_pos (by norm_num) hs).le
  · rw [← integral_halfTrace_linkTilt hs]
    have hconst : (∫ _ : SUN 2,(1:ℝ) ∂linkTilt s)=1 := by simp
    rw [← hconst]
    apply integral_mono
      (continuous_halfTrace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)
    intro U
    unfold halfTrace
    have h := re_trace_le_dim_of_mem_unitaryGroup (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
    norm_num at h
    linarith

end TruthMines.Results.YangMills4DMassGap.BesselEnergy
