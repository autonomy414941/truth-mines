import TruthMines.ThirteenBlockTripleCoverings.PositiveWeighting

set_option autoImplicit false

/-!
# Support compression in the range of the weight profile estimates

The unconstrained compression argument is in `PositiveWeighting`.
-/

namespace TruthMines.ThirteenBlockTripleCoverings

open Finset

/-- Positive weighting in the range needed for the degree and pair counts. -/
structure WeightingAt (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ)
    (M k : ℝ) : Prop where
  threeWise : IsThreeWiseIntersecting S
  pos : ∀ s ∈ S, 0 < w s
  sum_eq : ∑ s ∈ S, w s = M
  load_le : ∀ i : Fin 13, labelLoad S w i ≤ k
  lower : 12 ≤ k
  upper : k ≤ 27 / 2
  mass : 2 * k - 1 ≤ M

/-- The original normalization at density `52 / 27`. -/
abbrev NormalizedWeighting (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) :=
  WeightingAt S w 26 (27 / 2)

variable {M k : ℝ}

/-- Scale to mass `M` with loads bounded by `k` and discard zero weights. -/
lemma rescale_weighting (hlo : 12 ≤ k) (hhi : k ≤ 27 / 2) (hm : 2 * k - 1 ≤ M)
    {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K)
    (hK : 0 < K) (hsum : M * K ≤ k * ∑ s ∈ S, w s) :
    ∃ (S₀ : Finset (Finset (Fin 13))) (w₀ : Finset (Fin 13) → ℝ),
      S₀ ⊆ S ∧ WeightingAt S₀ w₀ M k := by
  obtain ⟨T, v, sub, h⟩ := rescale_positive (M := M) (k := k)
    (by linarith) (by linarith) h3 hfeas hK hsum
  exact ⟨T, v, sub, h.threeWise, h.pos, h.sum_eq, h.load_le, hlo, hhi, hm⟩

/-- When `14 ≤ S.card`, the 13-label incidence linear map `(S → ℝ) →ₗ[ℝ] (Fin 13 → ℝ)` has a
nontrivial kernel vector, yielding a strictly smaller positive support family. -/
lemma shrink_normalized_step {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) (hcard : 14 ≤ S.card) :
    ∃ (S₁ : Finset (Finset (Fin 13))) (w₁ : Finset (Fin 13) → ℝ),
      S₁.card < S.card ∧ WeightingAt S₁ w₁ M k := by
  have hpos : PositiveWeighting S w M k :=
    ⟨hnorm.threeWise, hnorm.pos, hnorm.sum_eq, hnorm.load_le⟩
  obtain ⟨T, v, size, h⟩ := shrink_positive_step (M := M) (k := k)
    (by linarith [hnorm.mass, hnorm.lower]) (by linarith [hnorm.lower]) hpos hcard
  exact ⟨T, v, size, h.threeWise, h.pos, h.sum_eq, h.load_le,
    hnorm.lower, hnorm.upper, hnorm.mass⟩

/-- Strong induction on `S.card` compresses any normalized weighting to at most `13` positive
supports. -/
lemma compress_normalized_le_thirteen :
    ∀ (n : ℕ) {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ},
      S.card ≤ n → WeightingAt S w M k →
      ∃ (S_opt : Finset (Finset (Fin 13))) (w_opt : Finset (Fin 13) → ℝ),
        S_opt.card ≤ 13 ∧ WeightingAt S_opt w_opt M k := by
  intro n S w hle hnorm
  have hpos : PositiveWeighting S w M k :=
    ⟨hnorm.threeWise, hnorm.pos, hnorm.sum_eq, hnorm.load_le⟩
  obtain ⟨T, v, size, h⟩ := compress_positive_le_thirteen (M := M) (k := k)
    (by linarith [hnorm.mass, hnorm.lower]) (by linarith [hnorm.lower]) n hle hpos
  exact ⟨T, v, size, h.threeWise, h.pos, h.sum_eq, h.load_le,
    hnorm.lower, hnorm.upper, hnorm.mass⟩

/-- Original rescaling at mass `26` and capacity `27 / 2`. -/
lemma rescale_to_normalized {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K)
    (hK : 0 < K) (hsum : (52 : ℝ) / 27 * K ≤ ∑ s ∈ S, w s) :
    ∃ (S₀ : Finset (Finset (Fin 13))) (w₀ : Finset (Fin 13) → ℝ),
      S₀ ⊆ S ∧ NormalizedWeighting S₀ w₀ :=
  rescale_weighting (by norm_num) (by norm_num) (by norm_num) h3 hfeas hK (by linarith)

/-- **Support Compression Theorem**: Every feasible weighting on a three-wise intersecting support
family over `Fin 13` with total weight at least `(52 / 27) * K` (`0 < K`) yields a normalized
strictly positive weighting of total `26` and label capacity `27 / 2` on at most `13` supports. -/
theorem compress_to_thirteen_positive_supports
    {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K)
    (hK : 0 < K) (hsum : (52 : ℝ) / 27 * K ≤ ∑ s ∈ S, w s) :
    ∃ (S_opt : Finset (Finset (Fin 13))) (w_opt : Finset (Fin 13) → ℝ),
      S_opt.card ≤ 13 ∧ NormalizedWeighting S_opt w_opt := by
  rcases rescale_to_normalized h3 hfeas hK hsum with ⟨S₀, w₀, -, hnorm₀⟩
  exact compress_normalized_le_thirteen S₀.card le_rfl hnorm₀

end TruthMines.ThirteenBlockTripleCoverings
