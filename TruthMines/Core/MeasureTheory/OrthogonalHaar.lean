module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.Matrix

/-!
# Haar probability and the orthogonal action on Euclidean space

The orthogonal group acts transitively on the unit sphere by Householder reflections.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.OrthogonalHaar

open _root_.MeasureTheory Set Finset
open scoped Matrix BigOperators

/-- The orthogonal group `O(d)` as a subgroup of `d × d` real matrices. -/
abbrev Orth (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

/-! ## Compactness, topological group structure, and Haar probability measure on `O(d)` -/

private theorem continuous_matrix_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) := by
  change Continuous (fun A : Fin d → Fin d → ℝ => A i j)
  exact (continuous_apply j).comp (continuous_apply i)

private theorem continuous_matrix_mul (d : ℕ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

private theorem continuous_matrix_transpose (d : ℕ) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => Aᵀ) :=
  continuous_id.matrix_transpose

instance instCompactSpaceOrth (d : ℕ) : CompactSpace (Orth d) := by
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) =
        (fun A : Matrix (Fin d) (Fin d) ℝ => A * Aᵀ) ⁻¹' {1} := by
      ext A
      simp [SetLike.mem_coe, Matrix.mem_orthogonalGroup_iff]
    rw [heq]
    have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A * Aᵀ) :=
      (continuous_matrix_mul d).comp (continuous_id.prodMk (continuous_matrix_transpose d))
    exact isClosed_singleton.preimage hcont
  let box : Set (Matrix (Fin d) (Fin d) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box := by
    change IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1)
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆ box := by
    intro A hA i _ j _
    have hnorm : ‖A i j‖ ≤ 1 := entry_norm_bound_of_unitary hA i j
    rw [Real.norm_eq_abs, abs_le] at hnorm
    exact hnorm
  have hcomp : IsCompact (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    hbox.of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

instance instIsTopologicalGroupOrth (d : ℕ) : IsTopologicalGroup (Orth d) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_mul d).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have hinv : (fun g : Orth d => star (g.1 : Matrix (Fin d) (Fin d) ℝ)) =
        fun g : Orth d => g.1ᵀ := by
      funext g
      simp [Matrix.star_eq_conjTranspose]
    change Continuous (fun g : Orth d => star (g.1 : Matrix (Fin d) (Fin d) ℝ))
    rw [hinv]
    exact (continuous_matrix_transpose d).comp continuous_subtype_val

instance instMeasurableSpaceOrth (d : ℕ) : MeasurableSpace (Orth d) := borel (Orth d)

instance instBorelSpaceOrth (d : ℕ) : BorelSpace (Orth d) := ⟨rfl⟩

/-- The whole compact group `O(d)` as a `PositiveCompacts` set for normalizing Haar measure. -/
def orthUniv (d : ℕ) : TopologicalSpace.PositiveCompacts (Orth d) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- The left-invariant Borel probability Haar measure on `O(d)`. -/
noncomputable def orthHaar (d : ℕ) : Measure (Orth d) :=
  Measure.haarMeasure (orthUniv d)

theorem orthHaar_univ (d : ℕ) : orthHaar d Set.univ = 1 :=
  Measure.haarMeasure_self

instance instIsProbabilityMeasureOrthHaar (d : ℕ) : IsProbabilityMeasure (orthHaar d) :=
  ⟨orthHaar_univ d⟩

instance instIsMulLeftInvariantOrthHaar (d : ℕ) : Measure.IsMulLeftInvariant (orthHaar d) :=
  Measure.isMulLeftInvariant_haarMeasure (orthUniv d)

/-! ## Action of `O(d)` on `EuclideanSpace ℝ (Fin d)` as linear isometries -/

/-- Matrix-vector action of `g ∈ O(d)` on `EuclideanSpace ℝ (Fin d)`. -/
def orthApply {d : ℕ} (g : Orth d) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => ∑ j : Fin d, g.1 i j * v.ofLp j)

theorem orthApply_coord {d : ℕ} (g : Orth d) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (orthApply g v).ofLp i = ∑ j : Fin d, g.1 i j * v.ofLp j := rfl

theorem orthApply_add {d : ℕ} (g : Orth d) (u v : EuclideanSpace ℝ (Fin d)) :
    orthApply g (u + v) = orthApply g u + orthApply g v := by
  ext i
  simp [orthApply_coord, mul_add, Finset.sum_add_distrib]

theorem orthApply_smul {d : ℕ} (g : Orth d) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    orthApply g (c • v) = c • orthApply g v := by
  ext i
  simp only [orthApply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem orthApply_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    orthApply (1 : Orth d) v = v := by
  ext i
  simp [orthApply_coord, Matrix.one_apply]

theorem orthApply_mul {d : ℕ} (g h : Orth d) (v : EuclideanSpace ℝ (Fin d)) :
    orthApply (g * h) v = orthApply g (orthApply h v) := by
  ext i
  change ∑ k : Fin d, (g.1 * h.1) i k * v.ofLp k =
    ∑ j : Fin d, g.1 i j * ∑ k : Fin d, h.1 j k * v.ofLp k
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem orthApply_inv_apply {d : ℕ} (g : Orth d) (v : EuclideanSpace ℝ (Fin d)) :
    orthApply g⁻¹ (orthApply g v) = v := by
  rw [← orthApply_mul, inv_mul_cancel, orthApply_one]

theorem orthApply_apply_inv {d : ℕ} (g : Orth d) (v : EuclideanSpace ℝ (Fin d)) :
    orthApply g (orthApply g⁻¹ v) = v := by
  rw [← orthApply_mul, mul_inv_cancel, orthApply_one]

theorem inner_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_sq_eq_sum {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, v.ofLp i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem inner_orthApply {d : ℕ} (g : Orth d) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (orthApply g u) (orthApply g v) = inner ℝ u v := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [orthApply_coord]
  have hgtg : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.2
  calc
    ∑ i : Fin d, (∑ j : Fin d, g.1 i j * u.ofLp j) * (∑ k : Fin d, g.1 i k * v.ofLp k)
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (g.1 i j * g.1 i k) * (u.ofLp j * v.ofLp k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : Fin d, ∑ k : Fin d, (∑ i : Fin d, g.1 i j * g.1 i k) * (u.ofLp j * v.ofLp k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin d, ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j k * (u.ofLp j * v.ofLp k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hjk : (∑ i : Fin d, g.1 i j * g.1 i k) = (g.1ᵀ * g.1) j k := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [hjk, hgtg]
    _ = ∑ j : Fin d, u.ofLp j * v.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => by simp [Matrix.one_apply]

theorem norm_orthApply {d : ℕ} (g : Orth d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖orthApply g v‖ = ‖v‖ := by
  have hsq : ‖orthApply g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_orthApply]
  nlinarith [norm_nonneg (orthApply g v), norm_nonneg v]

theorem inner_orthApply_left_inv {d : ℕ} (g : Orth d) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (orthApply g u) v = inner ℝ u (orthApply g⁻¹ v) := by
  conv_lhs => rw [← orthApply_apply_inv g v]
  exact inner_orthApply g u (orthApply g⁻¹ v)

/-- `g ∈ O(d)` packaged as a `LinearIsometryEquiv` of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def orthToLinearIsometryEquiv {d : ℕ} (g : Orth d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      { toFun := orthApply g
        map_add' := orthApply_add g
        map_smul' := orthApply_smul g }
      { toFun := orthApply g⁻¹
        map_add' := orthApply_add g⁻¹
        map_smul' := orthApply_smul g⁻¹ }
      (LinearMap.ext fun v => orthApply_apply_inv g v)
      (LinearMap.ext fun v => orthApply_inv_apply g v)
  norm_map' := norm_orthApply g

theorem orthToLinearIsometryEquiv_apply {d : ℕ} (g : Orth d) (v : EuclideanSpace ℝ (Fin d)) :
    orthToLinearIsometryEquiv g v = orthApply g v := rfl

theorem continuous_orthApply {d : ℕ} :
    Continuous (fun p : Orth d × EuclideanSpace ℝ (Fin d) => orthApply p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have h1 : Continuous (fun p : Orth d × EuclideanSpace ℝ (Fin d) => p.1.1 i j) :=
    (continuous_matrix_entry i j).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun p : Orth d × EuclideanSpace ℝ (Fin d) => p.2.ofLp j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_snd
  exact h1.mul h2

theorem continuous_orthApply_const {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun g : Orth d => orthApply g v) :=
  continuous_orthApply.comp (continuous_id.prodMk continuous_const)

/-! ## Householder reflections and transitivity of `O(d)` on `S^{d-1}` -/

/-- Householder reflection matrix across the hyperplane orthogonal to `z ≠ 0`. -/
noncomputable def householderMat {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (_hz : z ≠ 0) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j - (2 / ‖z‖ ^ 2) * (z.ofLp i * z.ofLp j)

theorem householderMat_mem_orth {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (hz : z ≠ 0) :
    householderMat z hz ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hz2_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hsum_sq : ∑ k : Fin d, z.ofLp k ^ 2 = ‖z‖ ^ 2 := (norm_sq_eq_sum z).symm
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, householderMat, Matrix.of_apply]
  have hexp :
      ∑ k : Fin d,
        ((1 : Matrix (Fin d) (Fin d) ℝ) i k - 2 / ‖z‖ ^ 2 * (z.ofLp i * z.ofLp k)) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) j k - 2 / ‖z‖ ^ 2 * (z.ofLp j * z.ofLp k)) =
      (∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j k)
        - 2 / ‖z‖ ^ 2 * (∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k * (z.ofLp j * z.ofLp k))
        - 2 / ‖z‖ ^ 2 * (∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j k * (z.ofLp i * z.ofLp k))
        + (2 / ‖z‖ ^ 2) ^ 2 * (z.ofLp i * z.ofLp j) * (∑ k : Fin d, z.ofLp k ^ 2) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, hsum_sq]
  have h1 : ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j k =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simp [Matrix.one_apply]
  have h2 : ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k * (z.ofLp j * z.ofLp k) =
      z.ofLp j * z.ofLp i := by
    simp [Matrix.one_apply]
  have h3 : ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j k * (z.ofLp i * z.ofLp k) =
      z.ofLp i * z.ofLp j := by
    simp [Matrix.one_apply]
  rw [h1, h2, h3]
  field_simp [hz2_ne]
  ring

/-- Transitivity of `O(d)` on the unit sphere `S^{d-1}`: any unit vector `u` can be mapped to any
unit vector `v` by an element of `O(d)`. -/
theorem exists_orth_apply_eq {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ g : Orth d, orthApply g u = v := by
  by_cases huv : u = v
  · exact ⟨1, by rw [orthApply_one, huv]⟩
  · let z : EuclideanSpace ℝ (Fin d) := u - v
    have hz : z ≠ 0 := sub_ne_zero.mpr huv
    let g : Orth d := ⟨householderMat z hz, householderMat_mem_orth z hz⟩
    refine ⟨g, ?_⟩
    have hz2_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hdot : 2 * (∑ j : Fin d, z.ofLp j * u.ofLp j) = ‖z‖ ^ 2 := by
      have hu2 : ∑ j : Fin d, u.ofLp j ^ 2 = 1 := by rw [← norm_sq_eq_sum, hu, one_pow]
      have hv2 : ∑ j : Fin d, v.ofLp j ^ 2 = 1 := by rw [← norm_sq_eq_sum, hv, one_pow]
      rw [norm_sq_eq_sum]
      have h1 : ∑ j : Fin d, (u.ofLp j - v.ofLp j) ^ 2 =
          (∑ j : Fin d, u.ofLp j ^ 2) + (∑ j : Fin d, v.ofLp j ^ 2) -
            2 * ∑ j : Fin d, u.ofLp j * v.ofLp j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin d, (u.ofLp j - v.ofLp j) * u.ofLp j =
          (∑ j : Fin d, u.ofLp j ^ 2) - ∑ j : Fin d, u.ofLp j * v.ofLp j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      change 2 * (∑ j : Fin d, (u.ofLp j - v.ofLp j) * u.ofLp j) =
        ∑ j : Fin d, (u.ofLp j - v.ofLp j) ^ 2
      rw [h1, h2, hu2, hv2]
      ring
    ext i
    rw [orthApply_coord]
    simp only [g, householderMat, Matrix.of_apply]
    have hsplit :
        ∑ j : Fin d,
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j - 2 / ‖z‖ ^ 2 * (z.ofLp i * z.ofLp j)) * u.ofLp j =
        (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * u.ofLp j) -
          (2 / ‖z‖ ^ 2 * z.ofLp i) * (∑ j : Fin d, z.ofLp j * u.ofLp j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hfirst : ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * u.ofLp j = u.ofLp i := by
      simp [Matrix.one_apply]
    rw [hfirst]
    have hcoeff : 2 / ‖z‖ ^ 2 * z.ofLp i * (∑ j : Fin d, z.ofLp j * u.ofLp j) = z.ofLp i := by
      have : 2 * (∑ j : Fin d, z.ofLp j * u.ofLp j) = ‖z‖ ^ 2 := hdot
      calc
        2 / ‖z‖ ^ 2 * z.ofLp i * (∑ j : Fin d, z.ofLp j * u.ofLp j)
            = z.ofLp i * ((2 * ∑ j : Fin d, z.ofLp j * u.ofLp j) / ‖z‖ ^ 2) := by ring
        _ = z.ofLp i * (‖z‖ ^ 2 / ‖z‖ ^ 2) := by rw [this]
        _ = z.ofLp i := by rw [div_self hz2_ne, mul_one]
    rw [hcoeff]
    change u.ofLp i - (u.ofLp i - v.ofLp i) = v.ofLp i
    ring

/-- First standard basis vector `e₀ ∈ EuclideanSpace ℝ (Fin d)` for `d ≥ 1`. -/
noncomputable def e0 (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1

theorem norm_e0 (d : ℕ) [NeZero d] : ‖e0 d‖ = 1 := by
  simp [e0]

theorem inner_e0 {d : ℕ} [NeZero d] (q : EuclideanSpace ℝ (Fin d)) :
    inner ℝ q (e0 d) = q.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ := by
  rw [inner_eq_sum]
  simp [e0]

end TruthMines.Core.MeasureTheory.OrthogonalHaar
