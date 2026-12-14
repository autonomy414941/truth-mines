/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.Matrix
public import TruthMines.GapMeasureUniqueness.Defs

/-!
# Right-Invariant Haar Probability Measure and Householder Transitivity on `U(ι)`

For any finite index type `ι` (`[Fintype ι] [DecidableEq ι]`), this module establishes:

* `CompactSpace (Matrix.unitaryGroup ι ℂ)` and `IsTopologicalGroup (Matrix.unitaryGroup ι ℂ)`.
* `unitaryRightHaar ι`: the Borel right-invariant Haar probability measure on
  `Matrix.unitaryGroup ι ℂ` (constructed as the inversion pushforward of left-invariant normalized
  Haar measure so `(unitaryRightHaar ι).map (· * V) = unitaryRightHaar ι` holds directly).
* `exists_unitary_apply_eq`: complex Householder reflection + phase alignment showing that
  `Matrix.unitaryGroup ι ℂ` acts transitively on the unit sphere of `EuclideanSpace ℂ ι`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Set Finset
open scoped BigOperators Matrix

namespace TruthMines.GapMeasureUniqueness

section GeneralIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-vector action on `EuclideanSpace ℂ ι`. -/
def genMatApply (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A.mulVec v.ofLp)

omit [DecidableEq ι] in
@[simp]
theorem genMatApply_ofLp (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (genMatApply A v).ofLp = A.mulVec v.ofLp := rfl

theorem genMatApply_one (v : EuclideanSpace ℂ ι) :
    genMatApply (1 : Matrix ι ι ℂ) v = v := by
  ext i
  simp [genMatApply]

omit [DecidableEq ι] in
theorem genMatApply_mul (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    genMatApply (A * B) v = genMatApply A (genMatApply B v) := by
  ext i
  simp [genMatApply, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
theorem genMatApply_add (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    genMatApply A (u + v) = genMatApply A u + genMatApply A v := by
  ext i
  simp [genMatApply, Matrix.mulVec_add]

omit [DecidableEq ι] in
theorem genMatApply_smul_real (A : Matrix ι ι ℂ) (c : ℝ) (v : EuclideanSpace ℂ ι) :
    genMatApply A (c • v) = c • genMatApply A v := by
  ext i
  change (A.mulVec ((c : ℂ) • v.ofLp)) i = (c : ℂ) * (A.mulVec v.ofLp i)
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
theorem inner_genMatApply_left (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (genMatApply A u) v = inner ℂ u (genMatApply Aᴴ v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [genMatApply_ofLp, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem norm_unitary_genMatApply (U : Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖genMatApply U.1 v‖ = ‖v‖ := by
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  have hsq : (‖genMatApply U.1 v‖ ^ 2 : ℝ) = ‖v‖ ^ 2 := by
    have h1 : inner ℂ (genMatApply U.1 v) (genMatApply U.1 v) = inner ℂ v v := by
      rw [inner_genMatApply_left, ← genMatApply_mul, hU, genMatApply_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (genMatApply U.1 v), norm_nonneg v]

/-- `U ∈ U(ι)` packaged as an `ℝ`-linear isometry equivalence of `EuclideanSpace ℂ ι`. -/
noncomputable def unitaryToRealLinearIsometryEquiv (U : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      { toFun := genMatApply U.1
        map_add' := genMatApply_add U.1
        map_smul' := genMatApply_smul_real U.1 }
      { toFun := genMatApply (U⁻¹).1
        map_add' := genMatApply_add (U⁻¹).1
        map_smul' := genMatApply_smul_real (U⁻¹).1 }
      (LinearMap.ext fun v => by
        change genMatApply U.1 (genMatApply (U⁻¹).1 v) = v
        rw [← genMatApply_mul]
        have : U.1 * (U⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel U)
        rw [this, genMatApply_one])
      (LinearMap.ext fun v => by
        change genMatApply (U⁻¹).1 (genMatApply U.1 v) = v
        rw [← genMatApply_mul]
        have : (U⁻¹).1 * U.1 = 1 := congr_arg Subtype.val (inv_mul_cancel U)
        rw [this, genMatApply_one])
  norm_map' := norm_unitary_genMatApply U

/-! ## Compactness, topological group structure, and right-invariant Haar probability measure -/

private theorem entry_norm_le_one_of_mem_unitaryGroup {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) : ‖A i j‖ ≤ 1 := by
  have hU : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  have hcol : ∑ k : ι, ‖A k j‖ ^ 2 = 1 := by
    have hjj := congr_arg Complex.re (congr_fun (congr_fun hU j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hjj
    rw [← hjj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖A i j‖ ^ 2 ≤ ∑ k : ι, ‖A k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖A k j‖) (Finset.mem_univ i)
  rw [hcol] at hle
  nlinarith [norm_nonneg (A i j)]

omit [DecidableEq ι] in
private theorem continuous_cmatrix_mul :
    Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_cmatrix_star :
    Continuous (fun A : Matrix ι ι ℂ => star A) :=
  continuous_star

instance instCompactSpaceUnitaryGroup : CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  have hclosed : IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
    have heq : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
        ((fun A : Matrix ι ι ℂ => star A * A) ⁻¹' {1}) ∩
        ((fun A : Matrix ι ι ℂ => A * star A) ⁻¹' {1}) := by
      ext A
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hA
        exact ⟨Matrix.mem_unitaryGroup_iff'.mp hA, Matrix.mem_unitaryGroup_iff.mp hA⟩
      · exact fun h => Matrix.mem_unitaryGroup_iff'.mpr h.1
    rw [heq]
    exact (isClosed_singleton.preimage
      (continuous_cmatrix_mul.comp (continuous_cmatrix_star.prodMk continuous_id))).inter
      (isClosed_singleton.preimage
        (continuous_cmatrix_mul.comp (continuous_id.prodMk continuous_cmatrix_star)))
  let box : Set (Matrix ι ι ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) ⊆ box := by
    intro A hA i _ j _
    simpa using entry_norm_le_one_of_mem_unitaryGroup hA i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance instIsTopologicalGroupUnitaryGroup : IsTopologicalGroup (Matrix.unitaryGroup ι ℂ) where
  continuous_mul :=
    (continuous_cmatrix_mul.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_inv :=
    (continuous_cmatrix_star.comp continuous_subtype_val).subtype_mk _

noncomputable instance instMeasurableSpaceUnitaryGroup :
    MeasurableSpace (Matrix.unitaryGroup ι ℂ) :=
  borel (Matrix.unitaryGroup ι ℂ)

instance instBorelSpaceUnitaryGroup : BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩

/-- Whole compact group `U(ι)` as a `PositiveCompacts` set for normalizing Haar measure. -/
def unitaryUniv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Left-invariant Borel probability Haar measure on `U(ι)`. -/
noncomputable def unitaryLeftHaar (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  Measure.haarMeasure (unitaryUniv ι)

instance instIsProbabilityMeasureUnitaryLeftHaar :
    IsProbabilityMeasure (unitaryLeftHaar ι) :=
  ⟨Measure.haarMeasure_self⟩

instance instIsMulLeftInvariantUnitaryLeftHaar :
    Measure.IsMulLeftInvariant (unitaryLeftHaar ι) :=
  Measure.isMulLeftInvariant_haarMeasure (unitaryUniv ι)

/-- Right-invariant Borel probability Haar measure on `U(ι)` (`inv_* unitaryLeftHaar`). -/
noncomputable def unitaryRightHaar (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  (unitaryLeftHaar ι).map Inv.inv

instance instIsProbabilityMeasureUnitaryRightHaar :
    IsProbabilityMeasure (unitaryRightHaar ι) :=
  ⟨by rw [unitaryRightHaar, Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem unitaryRightHaar_map_mul_right (V : Matrix.unitaryGroup ι ℂ) :
    (unitaryRightHaar ι).map (fun U => U * V) = unitaryRightHaar ι := by
  unfold unitaryRightHaar
  rw [Measure.map_map (continuous_mul_const V).measurable continuous_inv.measurable]
  have hcomp : ((fun U : Matrix.unitaryGroup ι ℂ => U * V) ∘ Inv.inv) =
      (Inv.inv ∘ fun U : Matrix.unitaryGroup ι ℂ => V⁻¹ * U) := by
    ext1 U
    simp [mul_inv_rev]
  rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_const_mul V⁻¹).measurable,
    map_mul_left_eq_self (unitaryLeftHaar ι) V⁻¹]

/-! ## Complex Householder reflections and transitivity of `U(ι)` on the unit sphere -/

/-- Complex Householder reflection matrix `I - (2 / ‖z‖²) z z*` for `z ≠ 0`. -/
noncomputable def complexHouseholderMat (z : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    (1 : Matrix ι ι ℂ) i j - ((2 / ‖z‖ ^ 2 : ℝ) : ℂ) * (z.ofLp i * star (z.ofLp j))

theorem complexHouseholderMat_conjTranspose (z : EuclideanSpace ℂ ι) :
    (complexHouseholderMat z)ᴴ = complexHouseholderMat z := by
  ext i j
  simp only [Matrix.conjTranspose_apply, complexHouseholderMat, Matrix.of_apply, star_sub,
    star_mul', Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  by_cases hij : j = i
  · subst hij
    simp [mul_comm]
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji, mul_comm]

theorem complexHouseholderMat_mem_unitary {z : EuclideanSpace ℂ ι} (hz : z ≠ 0) :
    complexHouseholderMat z ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change complexHouseholderMat z * (complexHouseholderMat z)ᴴ = 1
  rw [complexHouseholderMat_conjTranspose]
  have hz2_ne : (‖z‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hz2_cne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz2_ne
  have hsum : ∑ k : ι, star (z.ofLp k) * z.ofLp k = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa [dotProduct, Complex.ofReal_pow] using h1
  ext i j
  simp only [Matrix.mul_apply, complexHouseholderMat, Matrix.of_apply]
  set α : ℂ := ((2 / ‖z‖ ^ 2 : ℝ) : ℂ)
  have hexp :
      ∑ k : ι,
        ((1 : Matrix ι ι ℂ) i k - α * (z.ofLp i * star (z.ofLp k))) *
        ((1 : Matrix ι ι ℂ) k j - α * (z.ofLp k * star (z.ofLp j))) =
      (∑ k : ι, (1 : Matrix ι ι ℂ) i k * (1 : Matrix ι ι ℂ) k j) -
        α * (∑ k : ι, (1 : Matrix ι ι ℂ) i k * (z.ofLp k * star (z.ofLp j))) -
        α * (∑ k : ι, (z.ofLp i * star (z.ofLp k)) * (1 : Matrix ι ι ℂ) k j) +
        (α ^ 2 * z.ofLp i * star (z.ofLp j)) * (∑ k : ι, star (z.ofLp k) * z.ofLp k) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, hsum]
  have h1 : ∑ k : ι, (1 : Matrix ι ι ℂ) i k * (1 : Matrix ι ι ℂ) k j = (1 : Matrix ι ι ℂ) i j := by
    simp [Matrix.one_apply]
  have h2 : ∑ k : ι, (1 : Matrix ι ι ℂ) i k * (z.ofLp k * star (z.ofLp j)) =
      z.ofLp i * star (z.ofLp j) := by
    simp [Matrix.one_apply]
  have h3 : ∑ k : ι, (z.ofLp i * star (z.ofLp k)) * (1 : Matrix ι ι ℂ) k j =
      z.ofLp i * star (z.ofLp j) := by
    simp [Matrix.one_apply]
  rw [h1, h2, h3]
  dsimp only [α]
  push_cast
  field_simp [hz2_cne]
  ring

/-- Transitivity of `U(ι)` on the complex unit sphere: for any unit vectors `u, v`, there exists
`U ∈ Matrix.unitaryGroup ι ℂ` such that `genMatApply U.1 u = v`. -/
theorem exists_unitary_apply_eq {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : Matrix.unitaryGroup ι ℂ, genMatApply U.1 u = v := by
  let c : ℂ := inner ℂ u v
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hc
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hc)]
  have hω_star_mul : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm, Complex.ofReal_one, one_pow]
  have hω_mul_star : ω * star ω = 1 := by rw [mul_comm, hω_star_mul]
  have hω_c : star ω * c = (‖c‖ : ℂ) := by
    dsimp only [ω]
    split_ifs with hc
    · simp [hc]
    · have hcn : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', sq, mul_div_cancel_right₀ _ hcn]
  let v' : EuclideanSpace ℂ ι := (star ω) • v
  have hv'_norm : ‖v'‖ = 1 := by
    rw [norm_smul, norm_star, hω_norm, hv, one_mul]
  have huv'_inner : inner ℂ u v' = (‖c‖ : ℂ) := by
    rw [inner_smul_right, ← hω_c]
  have hv'u_inner : inner ℂ v' u = (‖c‖ : ℂ) := by
    rw [← inner_conj_symm, huv'_inner, Complex.conj_ofReal]
  have hscale_unitary : ∀ W : Matrix ι ι ℂ, W ∈ Matrix.unitaryGroup ι ℂ →
      (ω • W) ∈ Matrix.unitaryGroup ι ℂ := by
    intro W hW
    rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
    change (ω • W) * star (ω • W) = 1
    rw [star_smul, smul_mul_smul_comm, hω_mul_star, one_smul]
    exact hW
  by_cases huv' : u = v'
  · refine ⟨⟨ω • (1 : Matrix ι ι ℂ), hscale_unitary 1 (OneMemClass.one_mem _)⟩, ?_⟩
    ext i
    change ((ω • (1 : Matrix ι ι ℂ)).mulVec u.ofLp) i = v.ofLp i
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, huv']
    change ω * (star ω * v.ofLp i) = v.ofLp i
    rw [← mul_assoc, hω_mul_star, one_mul]
  · let z : EuclideanSpace ℂ ι := u - v'
    have hz : z ≠ 0 := sub_ne_zero.mpr huv'
    let W := complexHouseholderMat z
    have hW : W ∈ Matrix.unitaryGroup ι ℂ := complexHouseholderMat_mem_unitary hz
    refine ⟨⟨ω • W, hscale_unitary W hW⟩, ?_⟩
    have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hzu : ∑ k : ι, star (z.ofLp k) * u.ofLp k = ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 := by
      have h1 : ∑ k : ι, star (z.ofLp k) * u.ofLp k = inner ℂ z u := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      rw [h1]
      have h2 : inner ℂ z u = (1 : ℂ) - (‖c‖ : ℂ) := by
        dsimp only [z]
        rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu, hv'u_inner]
        norm_num
      have h3 : ((‖z‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) - 2 * (‖c‖ : ℂ) := by
        have hself := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
        have hexp : inner ℂ z z = (2 : ℂ) - 2 * (‖c‖ : ℂ) := by
          dsimp only [z]
          rw [inner_sub_left, inner_sub_right, inner_sub_right,
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv'_norm,
            huv'_inner, hv'u_inner]
          push_cast
          ring
        rw [hexp] at hself
        push_cast
        exact hself.symm
      rw [h2, h3]
      ring
    have hWu : ∀ i : ι, (W.mulVec u.ofLp) i = v'.ofLp i := by
      intro i
      simp only [W, complexHouseholderMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hsplit :
          ∑ k : ι,
            ((1 : Matrix ι ι ℂ) i k - ((2 / ‖z‖ ^ 2 : ℝ) : ℂ) * (z.ofLp i * star (z.ofLp k))) *
              u.ofLp k =
          (∑ k : ι, (1 : Matrix ι ι ℂ) i k * u.ofLp k) -
            (((2 / ‖z‖ ^ 2 : ℝ) : ℂ) * z.ofLp i) * (∑ k : ι, star (z.ofLp k) * u.ofLp k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hzu]
      have hfirst : ∑ k : ι, (1 : Matrix ι ι ℂ) i k * u.ofLp k = u.ofLp i := by
        simp [Matrix.one_apply]
      rw [hfirst]
      have hcancel : (((2 / ‖z‖ ^ 2 : ℝ) : ℂ) * z.ofLp i) * (((‖z‖ ^ 2 : ℝ) : ℂ) / 2) = z.ofLp i := by
        push_cast
        field_simp [hz_cne]
      rw [hcancel]
      change u.ofLp i - (u.ofLp i - v'.ofLp i) = v'.ofLp i
      ring
    ext i
    change ((ω • W).mulVec u.ofLp) i = v.ofLp i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hWu i]
    change ω * (star ω * v.ofLp i) = v.ofLp i
    rw [← mul_assoc, hω_mul_star, one_mul]

end GeneralIndex

end TruthMines.GapMeasureUniqueness
