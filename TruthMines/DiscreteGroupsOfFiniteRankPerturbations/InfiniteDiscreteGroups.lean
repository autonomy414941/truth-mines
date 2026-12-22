module

public import Mathlib.Analysis.RCLike.Lemmas
public import TruthMines.DiscreteGroupsOfFiniteRankPerturbations.Basic
public import TruthMines.DiscreteGroupsOfFiniteRankPerturbations.BoundedSums
public import TruthMines.DiscreteGroupsOfFiniteRankPerturbations.ContainsC0
public import TruthMines.DiscreteGroupsOfFiniteRankPerturbations.Renorming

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
open TruthMines.MazurRotationFiniteRankIsometry

namespace TruthMines.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The theorem on bounded sums for a group that acts by isometries on a linear copy `E` of `X`. -/
theorem exists_norm_map_sum_sub_le [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : X ≃ₗ[ℝ] E) {G : Subgroup (X ≃L[𝕜] X)}
    (hφ : ∀ g ∈ G, ∀ x, ‖φ (g x)‖ = ‖φ x‖) (hf : ∀ g ∈ G, IsFiniteRankPerturbation g)
    (hinf : (G : Set (X ≃L[𝕜] X)).Infinite) :
    ∃ g : ℕ → X ≃L[𝕜] X, (∀ n, g n ∈ G ∧ g n ≠ 1) ∧
      ∀ (A : Finset ℕ) (x : X), ‖φ (∑ n ∈ A, (g n x - x))‖ ≤ 4 * ‖φ x‖ := by
  let 𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E) :=
    { carrier := {h | ∃ g ∈ G, ∀ x, h (φ x) = φ (g x)}
      one_mem' := ⟨1, G.one_mem, fun x => rfl⟩
      mul_mem' := by
        rintro h h' ⟨g, hg, hh⟩ ⟨g', hg', hh'⟩
        refine ⟨g * g', G.mul_mem hg hg', fun x => ?_⟩
        change h (h' (φ x)) = φ (g (g' x))
        rw [hh', hh]
      inv_mem' := by
        rintro h ⟨g, hg, hh⟩
        refine ⟨g⁻¹, G.inv_mem hg, fun x => ?_⟩
        change h.symm (φ x) = φ (g.symm x)
        rw [LinearIsometryEquiv.symm_apply_eq, hh, g.apply_symm_apply] }
  have hlift : ∀ g ∈ G, ∃ h ∈ 𝒢, ∀ x, h (φ x) = φ (g x) := by
    intro g hg
    let e : E ≃ₗ[ℝ] E := (φ.symm.trans (g.toLinearEquiv.restrictScalars ℝ)).trans φ
    have he : ∀ x, e (φ x) = φ (g x) := fun x => by
      change φ (g (φ.symm (φ x))) = φ (g x)
      rw [φ.symm_apply_apply]
    refine ⟨⟨e, fun y => ?_⟩, ⟨g, hg, he⟩, he⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [he, hφ g hg]
  have h𝒢inf : (𝒢 : Set (E ≃ₗᵢ[ℝ] E)).Infinite := by
    intro hfin
    refine hinf ?_
    have h1 : ∀ h : E ≃ₗᵢ[ℝ] E, ∃ g : X ≃L[𝕜] X, h ∈ 𝒢 → ∀ x, h (φ x) = φ (g x) := by
      intro h
      by_cases hh : h ∈ 𝒢
      · obtain ⟨g, -, hg⟩ := hh
        exact ⟨g, fun _ => hg⟩
      · exact ⟨1, fun h => absurd h hh⟩
    choose ρ hρ using h1
    refine (hfin.image ρ).subset fun g hg => ?_
    obtain ⟨h, hh, hhg⟩ := hlift g hg
    refine ⟨h, hh, ?_⟩
    ext x
    exact φ.injective ((hρ h hh x).symm.trans (hhg x))
  have h𝒢fin : ∀ h ∈ 𝒢, IsFiniteRankIsometry h := by
    rintro h ⟨g, hg, hh⟩
    let M : Submodule 𝕜 X := ((g : X →ₗ[𝕜] X) - LinearMap.id).range
    have hM : FiniteDimensional 𝕜 M := hf g hg
    have hM' : FiniteDimensional ℝ (M.restrictScalars ℝ) := Module.Finite.trans (R := ℝ) 𝕜 M
    refine ⟨(M.restrictScalars ℝ).map (φ : X →ₗ[ℝ] E), inferInstance, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [hh, ← map_sub]
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨s, hs, hsum⟩ := exists_norm_sum_sub_le 𝒢 h𝒢fin h𝒢inf
  choose g hgG hg using fun n => (hs n).1
  refine ⟨g, fun n => ⟨hgG n, fun h => (hs n).2 ?_⟩, fun A x => ?_⟩
  · ext1 y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [hg, h]
    rfl
  · refine le_of_eq_of_le ?_ (hsum A (φ x))
    rw [map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_sub, ← hg]

/-- An infinite bounded group of finite-rank perturbations of the identity contains elements
`g n ≠ 1` such that the finite sums of the operators `g n - 1` are bounded. -/
theorem IsBoundedGroup.exists_norm_sum_sub_le {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hinf : (G : Set (X ≃L[𝕜] X)).Infinite) :
    ∃ (g : ℕ → X ≃L[𝕜] X) (K : ℝ), (∀ n, g n ∈ G ∧ g n ≠ 1) ∧
      ∀ (A : Finset ℕ) (x : X), ‖∑ n ∈ A, (g n x - x)‖ ≤ K * ‖x‖ := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := ⟨fun r c x => by
    change (r • c : 𝕜) • x = algebraMap ℝ 𝕜 r • c • x
    rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨C, hC⟩ := hb
  obtain ⟨E, φ, hφ1, hφ2, hφ⟩ := exists_isometric_model G hC
  obtain ⟨g, hg, hsum⟩ := exists_norm_map_sum_sub_le φ hφ hf hinf
  refine ⟨g, 4 * C, hg, fun A x => (hφ1 _).trans ((hsum A x).trans ?_)⟩
  have := hφ2 x
  linarith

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

end TruthMines.DiscreteGroupsOfFiniteRankPerturbations
