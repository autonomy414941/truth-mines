module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import Mathlib.Analysis.RCLike.Lemmas
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.BoundedSums
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.ContainsC0
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Renorming

/-!
# Infinite discrete groups and `c₀`

Let `G` be an infinite bounded group of automorphisms of a Banach space `X`, each a finite-rank
perturbation of the identity. If `G` is discrete in the strong operator topology, then `X` contains
a subspace isomorphic to `c₀`.

After renorming, `G` consists of isometries. By the theorem on bounded sums there are `g n ∈ G`,
different from `1`, such that the finite sums of the vectors `g n x - x` are bounded for each `x`.
Since `G` is discrete, there is a vector `x` for which `g n x - x` does not tend to zero.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry TruthMines.Results.HereditarilyIndecomposableIsometries

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The real isometries induced by finite-rank perturbations of the identity have finite rank. -/
theorem isFiniteRankIsometry_of_mem_map {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {φ : X ≃L[𝕜] E} {G : Subgroup (X ≃L[𝕜] X)}
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) {h : E ≃ₗᵢ[ℝ] E}
    (hh : h ∈ (inducedGroup φ G).map realIsometry) : IsFiniteRankIsometry h := by
  obtain ⟨h, ⟨g, hg, hh⟩, rfl⟩ := hh
  have : FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range := hf g hg
  let M : Submodule 𝕜 E := ((g : X →ₗ[𝕜] X) - LinearMap.id).range.map (φ : X →ₗ[𝕜] E)
  have hM : FiniteDimensional ℝ (M.restrictScalars ℝ) := Module.Finite.trans (R := ℝ) 𝕜 M
  exact ⟨M.restrictScalars ℝ, hM, fun y => (range_sub_one_eq_map hh).le ⟨y, rfl⟩⟩

/-- An infinite bounded group of finite-rank perturbations of the identity contains elements
`g n ≠ 1` such that the finite sums of the operators `g n - 1` are bounded. -/
theorem IsBoundedGroup.exists_norm_sum_sub_le {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hinf : (G : Set (X ≃L[𝕜] X)).Infinite) :
    ∃ (g : ℕ → X ≃L[𝕜] X) (K : ℝ), (∀ n, g n ∈ G ∧ g n ≠ 1) ∧
      ∀ (A : Finset ℕ) (x : X), ‖∑ n ∈ A, (g n x - x)‖ ≤ K * ‖x‖ := by
  obtain ⟨E, _, _, φ, hφ⟩ := hb.exists_isometric_model
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := isScalarTower_restrictScalars 𝕜 E
  let 𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E) := (inducedGroup φ G).map realIsometry
  choose! f hf𝒢 hfφ using fun g (hg : g ∈ G) => exists_mem_inducedGroup hφ hg
  have h𝒢inf : (𝒢 : Set (E ≃ₗᵢ[ℝ] E)).Infinite := by
    refine infinite_of_injOn_mapsTo (f := fun g => realIsometry (f g)) (fun g hg g' hg' h => ?_)
      (fun g hg => Subgroup.mem_map_of_mem _ (hf𝒢 g hg)) hinf
    ext x
    refine φ.injective ?_
    rw [← hfφ g hg, ← hfφ g' hg']
    exact DFunLike.congr_fun h (φ x)
  obtain ⟨s, hs, hsum⟩ := DiscreteGroupsOfFiniteRankPerturbations.exists_norm_sum_sub_le 𝒢
    (fun _ hh => isFiniteRankIsometry_of_mem_map hf hh) h𝒢inf
  have hsG : ∀ n, ∃ g ∈ G, ∀ x, s n (φ x) = φ (g x) := fun n => by
    obtain ⟨h, ⟨g, hg, hh⟩, hhs⟩ := (hs n).1
    exact ⟨g, hg, fun x => by rw [← hhs]; exact hh x⟩
  choose g hgG hg using hsG
  refine ⟨g, ‖(φ.symm : E →L[𝕜] X)‖ * (4 * ‖(φ : X →L[𝕜] E)‖), fun n => ⟨hgG n, fun h =>
    (hs n).2 ?_⟩, fun A x => ?_⟩
  · ext1 y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [hg, h]
    rfl
  · have h1 : ∑ n ∈ A, (g n x - x) = φ.symm (∑ n ∈ A, (s n (φ x) - φ x)) := by
      simp only [map_sum, map_sub, hg, φ.symm_apply_apply]
    rw [h1, mul_assoc, mul_assoc]
    refine ((φ.symm : E →L[𝕜] X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hsum A _).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ((φ : X →L[𝕜] E).le_opNorm x) (by norm_num)

/-- If a Banach space has an infinite bounded group of finite-rank perturbations of the identity
that is discrete in the strong operator topology, then it contains a subspace isomorphic to
`c₀`. -/
theorem containsC0_of_isSOTDiscrete [CompleteSpace X] {G : Subgroup (X ≃L[𝕜] X)}
    (hb : IsBoundedGroup G) (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hd : IsSOTDiscrete G)
    (hinf : (G : Set (X ≃L[𝕜] X)).Infinite) : ContainsC0 𝕜 X := by
  obtain ⟨g, K, hg, hsum⟩ := hb.exists_norm_sum_sub_le hf hinf
  obtain ⟨I, ε, hε, hI⟩ := hd.exists_finset
  have h1 : ∀ n, ∃ x ∈ I, ε ≤ ‖g n x - x‖ := by
    intro n
    by_contra! h
    exact (hg n).2 (hI (g n) (hg n).1 h)
  choose x hxI hx using h1
  obtain ⟨⟨z, hz⟩, hzinf⟩ := Finite.exists_infinite_fiber fun n => (⟨x n, hxI n⟩ : I)
  let ν : ℕ ↪ ((fun n => (⟨x n, hxI n⟩ : I)) ⁻¹' {⟨z, hz⟩} : Set ℕ) := Infinite.natEmbedding _
  have hν : ∀ k, x (ν k) = z := fun k => congrArg Subtype.val (ν k).2
  refine containsC0_of_norm_sum_le (x := fun k => g (ν k) z - z) (C := K * ‖z‖) hε
    (fun A => ?_) fun k => ?_
  · have h2 := hsum (A.map (ν.trans (Function.Embedding.subtype _))) z
    rwa [Finset.sum_map] at h2
  · have h2 := hx (ν k)
    rwa [hν k] at h2

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
