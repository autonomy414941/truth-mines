module

public import TruthMines.Results.LinearUniformity.Obstruction
public import TruthMines.Results.LinearUniformity.Rounding

/-!
# A superlinear obstruction for Green's Problem 89

For every constant C and all sufficiently large integers T there is a subset of
a binary vector space whose restriction to every linear subspace of codimension
at most C T has a nontrivial normalized Fourier coefficient larger than 1/T
in absolute value. This separates linear restrictions from affine restrictions.

See [Green, 100 Open Problems, Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
and [Green and Sanders](https://arxiv.org/abs/1510.08739).
-/

@[expose] public section

open Filter Module
open scoped Classical

namespace TruthMines.Results.LinearUniformity

private lemma transfer {n T : ℕ} (ht : 0 < T) (V : Submodule F (Cube n))
    (S : Set (Cube n)) (w : Cube n → ℕ)
    (hr : ∀ φ : V →ₗ[F] F,
      |∑ x : V, ((if (x : Cube n) ∈ S then ((2*T : ℕ) : ℝ) else 0) - w x) * sgn (φ x)| ≤
        Fintype.card V)
    (hs : ∀ φ : V →ₗ[F] F, φ ≠ 0 →
      |∑ x : V, if (x : Cube n) ∈ S then sgn (φ x) else 0| ≤ (Nat.card V : ℝ) / T) :
    Uniform (fun x : V => (w x : ℝ)) 4 := by
  intro φ hφ
  let L := ∑ x : V, if (x : Cube n) ∈ S then sgn (φ x) else 0
  let M := ∑ x : V, (w x : ℝ) * sgn (φ x)
  have hc : (0 : ℝ) < Fintype.card V := by positivity
  have ht' : (0 : ℝ) < T := by positivity
  have hL : |L| ≤ (Fintype.card V : ℝ) / T := by
    rw [← Nat.card_eq_fintype_card]
    exact hs φ hφ
  rw [le_div_iff₀ ht'] at hL
  have hL' := mul_le_mul_of_nonneg_right (abs_le.mp (le_refl |L|)).1 ht'.le
  have hL'' := mul_le_mul_of_nonneg_right (le_abs_self L) ht'.le
  have hM : |2 * (T : ℝ) * L - M| ≤ Fintype.card V := by
    have := hr φ
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Nat.cast_mul,
      Nat.cast_ofNat] at this
    simpa only [L, M, Finset.mul_sum, mul_ite, mul_zero] using this
  rw [coeff, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  change |M| ≤ _
  rw [abs_le] at hM ⊢
  constructor <;> nlinarith

/-- A nonzero binary linear form tests the deviation of the density on its
kernel from the density on the subspace. The sum is left unnormalized. -/
theorem superlinear_aux (C : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ (n : ℕ) (A : Set (Fin n → F)),
      ∀ V : Submodule F (Fin n → F), n ≤ finrank F V + C * T →
        ∃ φ : V →ₗ[F] F, φ ≠ 0 ∧
          (Nat.card V : ℝ) / T <
            |∑ x : V, if (x : Fin n → F) ∈ A then
              (if φ x = 0 then (1 : ℝ) else -1) else 0| := by
  obtain ⟨k, hk⟩ := many_blocks C
  filter_upwards [hk, eventually_gt_atTop (8 * cutoff k ^ 2)] with T hlarge hT
  have ht : 0 < T := by omega
  have hdim : C * T < finrank F (Boxes k T) := by
    unfold Boxes
    rw [finrank_pi_fintype]
    simpa only [rank_cube] using hlarge
  obtain ⟨n, hn, hround⟩ := ((eventually_ge_atTop (finrank F (Boxes k T))).and
    (round_weights (C*T) (2*T) (by positivity))).exists
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F (Boxes k T) ≤ finrank F (Cube n) by rwa [rank_cube])
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  have hp := LinearMap.range_eq_top.mpr (LinearMap.surjective_of_comp_eq_id L P hP)
  obtain ⟨S, hS⟩ := hround (fun x => weight (P x)) (fun x => weight_le (P x))
  refine ⟨n, S, fun V hV => ?_⟩
  by_contra! h
  have hu := transfer ht V S (fun x => weight (P x)) (hS V hV) h
  have hker : V ≤ P.ker := fun x hx =>
    obstruction hT (P.comp V.subtype) hu ⟨x, hx⟩
  have hle := Submodule.finrank_mono hker
  have hdim' := P.finrank_range_add_finrank_ker
  rw [hp, finrank_top, rank_cube] at hdim'
  apply (Nat.add_lt_add_of_lt_of_le hdim hle).not_ge
  rw [hdim', Nat.add_comm (C * T)]
  exact hV

end TruthMines.Results.LinearUniformity
