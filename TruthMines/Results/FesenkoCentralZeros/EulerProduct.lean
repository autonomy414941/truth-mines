module

public import TruthMines.Results.FesenkoCentralZeros.EulerLocal

/-!
# Uniform bounds from the number-field Hasse–Weil Euler product
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

private theorem telescope (n : ℕ) :
    ∏ k ∈ range n, stepFactor (k+2) = 2 * (n+1 : ℝ) / (n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ, ih, stepFactor]
    push_cast
    rw [show (1 : ℝ) - 1 / (n+2 : ℝ)^2 =
      (n+1 : ℝ)*(n+3)/(n+2)^2 by field_simp; ring]
    field_simp
    ring

variable {K : Type*} [Field K] [NumberField K]

private theorem over_prime (S : Finset (FinPlace K)) (k : ℕ) :
    ∏ v ∈ S with v.resPrime.val - 2 = k, stepFactor v.resPrime.val ≤
      stepFactor (k+2) ^ Module.finrank ℚ K := by
  let T := S.filter fun v ↦ v.resPrime.val - 2 = k
  have h : ∀ v ∈ T, v.resPrime.val = k + 2 := by
    intro v hv
    exact ((mem_filter.mp hv).2 ▸ Nat.sub_add_cancel v.resPrime.property.two_le).symm
  have hcard : T.card ≤ Module.finrank ℚ K := by
    rcases T.eq_empty_or_nonempty with hem|⟨v, hv⟩
    · simp [hem]
    have _ : Fact (k + 2).Prime := ⟨h v hv ▸ v.resPrime.property⟩
    exact (card_le_card (show T ⊆ pPlaces K (k+2) from fun w hw ↦
      mem_pPlaces.mpr (h w hw))).trans (card_pPlaces_le K (k+2))
  calc
    _ = ∏ _v ∈ T, stepFactor (k+2) := prod_congr rfl fun v hv ↦ congrArg stepFactor (h v hv)
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ (one_le_step _ (by omega)) hcard

private theorem finite_product (S : Finset (FinPlace K)) :
    ∏ v ∈ S, stepFactor v.resPrime.val ^ 2 ≤ (2 : ℝ) ^ (2 * Module.finrank ℚ K) := by
  let f : FinPlace K → ℕ := fun v ↦ v.resPrime.val - 2
  let n := S.sup f + 1
  have h : ∀ v ∈ S, f v ∈ range n :=
    fun v hv ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hv))
  rw [prod_pow, mul_comm 2, pow_mul, ← prod_fiberwise_of_maps_to h]
  apply pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ prod_nonneg fun v _ ↦
    le_trans zero_le_one (one_le_step _ v.resPrime.property.two_le))
  calc
    _ ≤ ∏ k ∈ range n, stepFactor (k+2) ^ Module.finrank ℚ K :=
      prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun v _ ↦
        le_trans zero_le_one (one_le_step _ v.resPrime.property.two_le))
        (fun k _ ↦ over_prime S k)
    _ ≤ _ := by
      rw [prod_pow, telescope]
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith

/-- Both the Hasse–Weil series and its reciprocal have modulus at most
2^(2d) throughout the closed half-plane Re s ≥ 3. -/
theorem series_estimates (W : WeierstrassCurve K) {s : ℂ} (hs : 3 ≤ s.re) :
    ‖W.LSeries s‖ ≤ (2 : ℝ) ^ (2 * Module.finrank ℚ K) ∧
    1 ≤ ‖W.LSeries s‖ * (2 : ℝ) ^ (2 * Module.finrank ℚ K) := by
  have ht : Tendsto (fun S : Finset (FinPlace K) ↦ ∏ v ∈ S, ‖numberFieldEulerFactor W s v‖)
      atTop (𝓝 ‖W.LSeries s‖) := by
    simp_rw [← norm_prod]
    exact (hasProd_numberFieldEulerFactor_LSeries W (s := s) (by linarith)).norm
  constructor
  · refine le_of_tendsto ht (Eventually.of_forall fun S ↦ ?_)
    exact (prod_le_prod₀ (fun v _ ↦ norm_nonneg _)
      (fun v _ ↦ (place_bounds W s hs v).1)).trans (finite_product S)
  · refine ge_of_tendsto (ht.mul_const _) (Eventually.of_forall fun S ↦ ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_product S)
      (prod_nonneg (fun v _ ↦ norm_nonneg (numberFieldEulerFactor W s v))))
    rw [← prod_mul_distrib]
    exact one_le_prod₀ (fun v _ ↦ (place_bounds W s hs v).2)

end TruthMines.Results.FesenkoCentralZeros
