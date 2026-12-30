module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.UnitaryCommutant
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Polarization
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Bicommutant
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Schur–Weyl duality in the tensor basis

The span of the place permutations is a unital star-subalgebra. Its
commutant is the span of the full matrix tensor powers, by symmetrization
and polarization. Transporting the existing von Neumann bicommutant
theorem to finite dimensions proves the special-unitary tensor-power
commutant is exactly the span of the place permutations, in every rank
and tensor degree.

This is the commutant form of Schur–Weyl duality used in
Collins–Śniady, CMP 264 (2006), Proposition 2.2 and Corollary 2.4.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix Set
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
  TruthMines.Core.NumberTheory.Transcendence.TPower

open TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {N k : ℕ}

/-- The linear span of the genuine tensor leg-permutation operators. -/
def placeSpan (N k : ℕ) : Submodule ℂ (TensorMat N k) :=
  Submodule.span ℂ (Set.range (placeMatrix (N := N) (k := k)))

/-- The linear span of the full matrix tensor-power action. -/
def tensorSpan (N k : ℕ) : Submodule ℂ (TensorMat N k) :=
  Submodule.span ℂ (Set.range (tmat (Fin k) : FundamentalMat N → TensorMat N k))

theorem placeMatrix_mem_span (σ : Equiv.Perm (Fin k)) :
    placeMatrix (N := N) σ ∈ placeSpan N k :=
  Submodule.subset_span ⟨σ,rfl⟩

theorem tensorPower_mem_span (A : FundamentalMat N) : tmat (Fin k) A ∈ tensorSpan N k :=
  Submodule.subset_span ⟨A,rfl⟩

theorem placeSpan_mul {A B : TensorMat N k} (hA : A ∈ placeSpan N k)
    (hB : B ∈ placeSpan N k) : A * B ∈ placeSpan N k := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← map_mul]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ _ =>
    Submodule.smul_mem _ _ (placeMatrix_mem_span (τ*σ)))

theorem placeSpan_star {A : TensorMat N k} (hA : A ∈ placeSpan N k) :
    star A ∈ placeSpan N k := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  simp only [star_sum, star_smul, Matrix.star_eq_conjTranspose, placeMatrix_adjoint]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (placeMatrix_mem_span σ⁻¹)

/-- The represented group algebra of the symmetric group, as a star-subalgebra. -/
def placeAlgebra (N k : ℕ) : StarSubalgebra ℂ (TensorMat N k) where
  carrier := (placeSpan N k : Set _)
  mul_mem' := placeSpan_mul
  one_mem' := by
    change 1 ∈ placeSpan N k
    simpa only [map_one] using placeMatrix_mem_span (N := N) (k := k) 1
  add_mem' := (placeSpan N k).add_mem
  zero_mem' := (placeSpan N k).zero_mem
  algebraMap_mem' z := by
    change algebraMap ℂ (TensorMat N k) z ∈ placeSpan N k
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (by simpa only [map_one] using placeMatrix_mem_span (N := N) (k := k) 1)
  star_mem' := placeSpan_star

private theorem matrix_unit_symmetrized_mem (i j : MultiIndex N k) (z : ℂ) :
    (∑ σ : Equiv.Perm (Fin k), placeMatrix σ * Matrix.single i j z * (placeMatrix σ)ᴴ) ∈
      tensorSpan N k := by
  have hz : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    ext x y; simp [Matrix.single_apply]
  simp only [hz, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, ← tensorMatrix_single,
    sum_place_conj_tensorMatrix]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ =>
    Submodule.smul_mem _ _ (tensorPower_mem_span _))

/-- Every member of the commutant of the place permutation matrices is
a linear combination of ordinary matrix tensor powers. -/
theorem commutant_place_mem_tensorSpan (T : TensorMat N k)
    (h : ∀ σ : Equiv.Perm (Fin k), Commute T (placeMatrix σ)) :
    T ∈ tensorSpan N k := by
  have hconj (σ : Equiv.Perm (Fin k)) :
      placeMatrix σ * T * (placeMatrix σ)ᴴ = T := by
    have hu : placeMatrix (N := N) σ * (placeMatrix σ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (placeMatrix_unitary σ)
    rw [← (h σ).eq, Matrix.mul_assoc, hu, mul_one]
  have hsum : (∑ σ : Equiv.Perm (Fin k), placeMatrix σ * T * (placeMatrix σ)ᴴ) ∈ tensorSpan N k := by
    have hsingle (σ : Equiv.Perm (Fin k)) : placeMatrix σ * T * (placeMatrix σ)ᴴ =
        ∑ i : MultiIndex N k, ∑ j : MultiIndex N k,
          placeMatrix σ * Matrix.single i j (T i j) * (placeMatrix σ)ᴴ := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single T]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    simp only [hsingle]
    rw [Finset.sum_comm]
    apply Submodule.sum_mem
    intro i _
    rw [Finset.sum_comm]
    exact Submodule.sum_mem _ fun j _ => matrix_unit_symmetrized_mem i j (T i j)
  simp only [hconj, Finset.sum_const, Finset.card_univ] at hsum
  have hn : (Fintype.card (Equiv.Perm (Fin k)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hh := Submodule.smul_mem (tensorSpan N k) (Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ hsum
  simpa [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hn] using hh

private theorem commute_mem_tensorSpan {T X : TensorMat N k} (hN : 0 < N)
    (hT : CommutesSUN T) (hX : X ∈ tensorSpan N k) : Commute T X := by
  have hle : tensorSpan N k ≤ (Subalgebra.centralizer ℂ ({T} : Set (TensorMat N k))).toSubmodule :=
    Submodule.span_le.mpr (by
      rintro _ ⟨A,rfl⟩
      change _ ∈ Subalgebra.centralizer ℂ _
      rw [Subalgebra.mem_centralizer_iff]
      intro g hg
      have : g = T := by simpa using hg
      subst g
      exact (commute_all_tensorPower hN hT A).eq)
  have hh : X ∈ Subalgebra.centralizer ℂ ({T} : Set (TensorMat N k)) := hle hX
  rw [Subalgebra.mem_centralizer_iff] at hh
  exact hh T (Set.mem_singleton T)

-- A finite-dimensional matrix star-subalgebra is already its bicommutant.
-- This uses the existing von Neumann theorem, not a new proof by assumption.
private theorem matrix_bicommutant_mem (B : StarSubalgebra ℂ (TensorMat N k)) (T : TensorMat N k)
    (hT : ∀ X : TensorMat N k, (∀ Y ∈ B, Commute X Y) → Commute T X) : T ∈ B := by
  let H := EuclideanSpace ℂ (MultiIndex N k)
  let e : TensorMat N k ≃⋆ₐ[ℂ] (H →L[ℂ] H) := Matrix.toEuclideanCLM
  let A : StarSubalgebra ℂ (H →L[ℂ] H) := B.map e.toStarAlgHom
  have hcentral : e T ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) := by
    intro X hX
    have hZ (Y : TensorMat N k) (hY : Y ∈ B) : Commute (e.symm X) Y := by
      have hh := congrArg e.symm (hX (e Y) (StarSubalgebra.mem_map.mpr ⟨Y,hY,rfl⟩)).symm
      change e.symm X * Y = Y * e.symm X
      simpa only [map_mul, e.symm_apply_apply] using hh
    have hh := congrArg e (hT (e.symm X) hZ).eq.symm
    simpa only [map_mul, e.apply_symm_apply] using hh
  let p := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  let S := A.toSubalgebra.toSubmodule.map p.toLinearMap
  have hSet : p '' (A : Set (H →L[ℂ] H)) = (S : Set (H →Lₚₜ[ℂ] H)) := rfl
  have : ContinuousSMul ℂ (H →Lₚₜ[ℂ] H) := by
    constructor
    apply PointwiseConvergenceCLM.continuous_of_continuous_eval
    intro x
    have hc : Continuous (fun Z : H →Lₚₜ[ℂ] H => Z x) := continuous_eval_const x
    change Continuous (fun q : ℂ × (H →Lₚₜ[ℂ] H) => q.1 • q.2 x)
    exact continuous_fst.smul (hc.comp continuous_snd)
  have hclosed : IsClosed (S : Set (H →Lₚₜ[ℂ] H)) := Submodule.closed_of_finiteDimensional S
  have hclosed' : IsClosed (p '' (A : Set (H →L[ℂ] H))) := hSet.symm ▸ hclosed
  have hCA : Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) = A :=
    ((bicommutant_eq_self_tfae A).out 1 2).mpr hclosed'
  have hA : e T ∈ A := by
    rwa [hCA] at hcentral
  obtain ⟨Z,hZ,hZT⟩ := StarSubalgebra.mem_map.mp hA
  have : Z = T := e.injective hZT
  exact this ▸ hZ

/-- **Schur–Weyl duality, commutant form.** For every rank N≥1 and
tensor degree k, an operator commutes with the genuine SU(N) tensor
power exactly when it is in the linear span of the ordinary place
permutations. In particular no stable-range condition k≤N is needed. -/
theorem schurWeyl_commutant (hN : 0 < N) (T : TensorMat N k) :
    CommutesSUN T ↔ T ∈ placeSpan N k := by
  constructor
  · intro hT
    change T ∈ placeAlgebra N k
    apply matrix_bicommutant_mem
    intro X hX
    apply commute_mem_tensorSpan hN hT
    exact commutant_place_mem_tensorSpan X (fun σ => hX _ (show placeMatrix σ ∈ placeAlgebra N k from placeMatrix_mem_span σ))
  · intro hT
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hT
    intro U
    exact Commute.sum_left _ _ _ (fun σ _ =>
      (commute_tensorPower_placeMatrix U.val σ).smul_left _)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
