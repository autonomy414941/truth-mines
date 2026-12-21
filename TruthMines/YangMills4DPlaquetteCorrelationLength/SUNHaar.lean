module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Compact `SU(N)` Bi-Invariant Probability Haar Measure

Foundational Lie-group infrastructure for 4D non-Abelian `SU(N)` (`N ≥ 2`) Wilson lattice
Yang–Mills theory: compactness, topological group structure, and normalized **bi-invariant** Borel
probability Haar measure `sunHaar N` on `SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ` (left,
right, and inversion invariant).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-- The special unitary gauge group `SU(N)` of `N × N` complex unitary matrices of determinant `1`. -/
abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

/-! ## Section 1: Compactness and Bi-Invariant Probability Haar Measure on `SU(N)` -/

private theorem continuous_matrix_mul_complex (N : ℕ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

private theorem continuous_matrix_conjTranspose_complex (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
  continuous_id.matrix_conjTranspose

private theorem continuous_matrix_det_complex (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.det) :=
  continuous_id.matrix_det

theorem entry_norm_le_one_of_mem_unitaryGroup {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ‖U i j‖ ≤ 1 := by
  have hrow := TruthMines.Core.unitary_row_normSq_sum hU i
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

instance instCompactSpaceSUN (N : ℕ) : CompactSpace (SUN N) := by
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin N) ℂ :
      Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        ((fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ * A) ⁻¹' {1}) ∩
        ((fun A : Matrix (Fin N) (Fin N) ℂ => A.det) ⁻¹' {1}) := by
      ext A
      simp [SetLike.mem_coe, Matrix.mem_specialUnitaryGroup_iff,
        Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    rw [heq]
    have hc1 : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ * A) :=
      (continuous_matrix_mul_complex N).comp
        ((continuous_matrix_conjTranspose_complex N).prodMk continuous_id)
    exact (isClosed_singleton.preimage hc1).inter
      (isClosed_singleton.preimage (continuous_matrix_det_complex N))
  let box : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆ box := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_le_one_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp hA).1) i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance instIsTopologicalGroupSUN (N : ℕ) : IsTopologicalGroup (SUN N) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_mul_complex N).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun g : SUN N => star (g.1 : Matrix (Fin N) (Fin N) ℂ))
    have hinv : (fun g : SUN N => star (g.1 : Matrix (Fin N) (Fin N) ℂ)) =
        fun g : SUN N => g.1ᴴ := by
      funext g
      simp [Matrix.star_eq_conjTranspose]
    rw [hinv]
    exact (continuous_matrix_conjTranspose_complex N).comp continuous_subtype_val

noncomputable instance instMeasurableSpaceSUN (N : ℕ) : MeasurableSpace (SUN N) := borel (SUN N)

instance instBorelSpaceSUN (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

/-- The full compact group `SU(N)` as a `PositiveCompacts` normalization set. -/
noncomputable def sunUniv (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized bi-invariant Borel probability Haar measure on `SU(N)`. -/
noncomputable def sunHaar (N : ℕ) : Measure (SUN N) :=
  Measure.haarMeasure (sunUniv N)

theorem sunHaar_univ (N : ℕ) : sunHaar N Set.univ = 1 :=
  Measure.haarMeasure_self

instance instIsProbabilityMeasureSUNHaar (N : ℕ) : IsProbabilityMeasure (sunHaar N) :=
  ⟨sunHaar_univ N⟩

instance instIsHaarMeasureSUNHaar (N : ℕ) : Measure.IsHaarMeasure (sunHaar N) :=
  Measure.isHaarMeasure_haarMeasure (sunUniv N)

instance instIsMulLeftInvariantSUNHaar (N : ℕ) : Measure.IsMulLeftInvariant (sunHaar N) :=
  Measure.isMulLeftInvariant_haarMeasure (sunUniv N)

/-- Conjugation `x ↦ g⁻¹ * x * g` as a continuous group automorphism of `SU(N)`. -/
noncomputable def sunConjEquiv {N : ℕ} (g : SUN N) : SUN N ≃ₜ* SUN N where
  toFun x := g⁻¹ * x * g
  invFun x := g * x * g⁻¹
  left_inv x := by group
  right_inv x := by group
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

instance instIsMulRightInvariantSUNHaar (N : ℕ) : Measure.IsMulRightInvariant (sunHaar N) where
  map_mul_right_eq_self g := by
    let φ := sunConjEquiv (N := N) g
    have hconj : (sunHaar N).map φ = sunHaar N := by
      have h1 := MeasureTheory.mulEquivHaarChar_smul_map (sunHaar N) φ
      rw [MeasureTheory.mulEquivHaarChar_eq_one_of_compactSpace φ, one_smul] at h1
      exact h1
    have hcomp : (fun x : SUN N => x * g) = (fun y : SUN N => g * y) ∘ ⇑φ := by
      funext x
      change x * g = g * (g⁻¹ * x * g)
      group
    have hφ_meas : Measurable (⇑φ) := (map_continuous φ).measurable
    rw [hcomp, ← Measure.map_map (measurable_const_mul g) hφ_meas,
      hconj, (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self g]

instance instIsInvInvariantSUNHaar (N : ℕ) : Measure.IsInvInvariant (sunHaar N) where
  inv_eq_self := by
    let ν : Measure (SUN N) := Measure.map Inv.inv (sunHaar N)
    have hν_left : Measure.IsMulLeftInvariant ν := ⟨by
      intro g
      have hcomp : (fun y : SUN N => g * y) ∘ (Inv.inv : SUN N → SUN N) =
          (Inv.inv : SUN N → SUN N) ∘ (fun x : SUN N => x * g⁻¹) := by
        funext x
        change g * x⁻¹ = (x * g⁻¹)⁻¹
        group
      dsimp only [ν]
      rw [Measure.map_map (measurable_const_mul g) measurable_inv, hcomp,
        ← Measure.map_map measurable_inv (measurable_mul_const g⁻¹),
        (instIsMulRightInvariantSUNHaar N).map_mul_right_eq_self g⁻¹]⟩
    have hν_reg : Measure.Regular ν :=
      Measure.Regular.map (Homeomorph.inv (SUN N))
    have hν_smul : ν = Measure.haarScalarFactor ν (sunHaar N) • sunHaar N :=
      Measure.isMulLeftInvariant_eq_smul_of_regular ν (sunHaar N)
    have hν_univ : ν Set.univ = 1 := by
      dsimp only [ν]
      rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, sunHaar_univ]
    have hfactor : (Measure.haarScalarFactor ν (sunHaar N) : ENNReal) = 1 := by
      have hu := congrArg (fun m : Measure (SUN N) => m Set.univ) hν_smul
      rw [hν_univ, Measure.smul_apply, sunHaar_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
      exact hu.symm
    change ν = sunHaar N
    rw [hν_smul]
    have hnn : Measure.haarScalarFactor ν (sunHaar N) = 1 := by exact_mod_cast hfactor
    rw [hnn, one_smul]

end TruthMines.YangMills4DPlaquetteCorrelationLength
