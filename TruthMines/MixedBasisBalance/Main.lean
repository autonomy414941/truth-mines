module

public import TruthMines.MixedBasisBalance.Uniform
public import TruthMines.MixedBasisBalance.Localization

/-!
# Simultaneous Hamming balance in arbitrary binary bases

For any fixed number of coordinate systems and any positive constant times
the standard deviation, a positive fraction of the cube lies in all the
corresponding central regions, uniformly over the bases and translations.
-/

@[expose] public section

namespace TruthMines.MixedBasisBalance

open Finset Real
open scoped BigOperators Classical

/-- Hamming distance in the displayed coordinates. -/
def dist {n : ℕ} (x y : Cube n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

variable {k n : ℕ}

private noncomputable def scores (L : Frames k n) (b : Fin k → Cube n)
    (x : Cube n) (i : Fin k) : ℝ := (∑ j, sgn (L i x j + b i j)) / √n

private theorem score_eq (L : Frames k n) (b : Fin k → Cube n) (x : Cube n) (i : Fin k) :
    scores L b x i = ((n:ℝ) - 2 * dist (L i x) (b i)) / √n := by
  have he (a d : F) : sgn (a + d) = 1 - 2 * (if a ≠ d then (1:ℝ) else 0) := by
    have hz : a + d = 0 ↔ a = d := by
      rw [← neg_eq_iff_add_eq_zero, neg_eq_iff_add_eq_zero.mpr (twice_eq_zero a)]
    unfold sgn
    by_cases h : a = d <;> norm_num [hz,h,twice_eq_zero]
  simp only [scores, he, sum_sub_distrib, ← mul_sum, sum_boole, dist, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem score_mgf (hn : 0 < (n:ℝ)) (L : Frames k n) (b : Fin k → Cube n)
    (i : Fin k) :
    (𝔼 x, (exp (scores L b x i) + exp (-scores L b x i))) ≤ 2 * exp (1/2) := by
  have he : n * ((1 / √n)^2 / 2) = 1/2 := by
    rw [div_pow, Real.sq_sqrt hn.le, ← mul_div_assoc, mul_div_cancel₀ _ hn.ne', one_pow]
  have hp := frame_mgf (L i) (b i) (1 / √n)
  have hm := frame_mgf (L i) (b i) (-(1 / √n))
  rw [he] at hp
  rw [neg_sq, he] at hm
  rw [expect_add_distrib, two_mul]
  simpa only [scores, neg_mul, div_mul_eq_mul_div, one_mul] using add_le_add hp hm

private theorem score_cos {T δ : ℝ} (L : Frames k n) (b : Fin k → Cube n)
    (h : ∀ a : Ix k n → ℝ, (∀ i, |a i| ≤ T / √n) →
      -δ ≤ 𝔼 x, cos (∑ i, a i * χ (coords L i) x))
    (t : Fin k → ℝ) (ht : ∀ i, |t i| ≤ T) :
    -δ ≤ 𝔼 x, cos (∑ i, t i * scores L b x i) := by
  let a := fun p : Ix k n => t p.1 / √n * sgn (b p.1 p.2)
  have ha (p) : |a p| ≤ T / √n := by
    unfold a
    rw [abs_mul, abs_sgn, mul_one, abs_div, abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (ht _) (sqrt_nonneg _)
  have he (x : Cube n) : ∑ i, t i * scores L b x i = ∑ p, a p * χ (coords L p) x := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    unfold scores
    rw [div_eq_mul_inv, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [a, χ, coords_apply, sgn_add]
    ring
  simp_rw [he]
  exact h a ha

/-- No fixed number of translated Hamming balls of radius
`n / 2 - c * √n` in arbitrary separate bases covers the binary cube in large
dimension. Even after including all the antipodal balls, a positive proportion
is missed. The bases and centers can depend on the dimension. -/
theorem simultaneous_balance (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (L : Fin k → Cube n ≃ₗ[ZMod 2] Cube n) (b : Fin k → Cube n),
        δ * (Fintype.card (Cube n) : ℝ) ≤
          ((Finset.univ.filter fun x : Cube n =>
            ∀ i, |(dist (L i x) (b i) : ℝ) - n / 2| < c * Real.sqrt n).card : ℝ) := by
  by_cases hk : 0 < k
  case neg =>
    have : k = 0 := by omega
    subst k
    exact ⟨1,one_pos,0,fun _ _ _ _ => by simp⟩
  obtain ⟨T,δ,hT,hδ,h⟩ := localize k (show 0 ≤ 2 * exp (1/2) by positivity)
    (show 0 < 2 * c by positivity)
  obtain ⟨N,hN⟩ := cosine_lower hk hT hδ
  refine ⟨δ,hδ,N+1,?_⟩
  intro n hn L b
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp := h (scores L b) (score_mgf hn₀ L b) (score_cos L b (hN n (by omega) L))
  have he (x : Cube n) (i : Fin k) : |scores L b x i| < 2 * c ↔
      |(dist (L i x) (b i) : ℝ) - n / 2| < c * √n := by
    rw [score_eq, abs_div, abs_of_nonneg (sqrt_nonneg _), div_lt_iff₀ (by positivity),
      abs_lt, abs_lt]
    constructor <;> intro ha <;> constructor <;> linarith
  simp_rw [he] at hp
  rw [Fintype.expect_eq_sum_div_card, sum_boole, le_div_iff₀ (by positivity)] at hp
  exact hp

end TruthMines.MixedBasisBalance
