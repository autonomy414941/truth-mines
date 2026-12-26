module

public import TruthMines.Results.RepeatedFrameMinimizers.FrameOperator
public import TruthMines.Results.RepeatedFrameMinimizers.IntegerBalancing
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A quotient-dependent optimality interval for the finite frame potential

Write `s i j` for the squared overlaps and `R i` for their row sums.
The weighted frame operator with weights `1 / R i` gives `∑ i, 1 / R i ≤ d`.
A scalar rounding argument gives the complementary row estimate
`∑ j, (s i j) ^ (p / 2) ≥ 2 k + 1 - k (k + 1) / R i` for `0 < p ≤ 2 k / (k + 1)`.
At `k = N / d`, summation gives the balanced energy, including its integer correction.
-/

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

open scoped Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}

private lemma weighted_frame_bound {X : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (hX : IsUnitConfig X) (w : Fin N → ℝ) :
    2 * ∑ i, w i ≤ (d : ℝ) + ∑ i, w i ^ 2 * ∑ j, sqOverlap (X i) (X j) := by
  let A := ∑ i, (w i : 𝕜) • projMatrix (X i)
  have hA : A.IsHermitian := by
    unfold A Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (projMatrix_isHermitian _).eq]
    simp
  have ht : RCLike.re A.trace = ∑ i, w i := by
    unfold A
    rw [Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_projMatrix, hX i, one_pow, RCLike.ofReal_one,
      mul_one, RCLike.ofReal_re]
  have hs : RCLike.re (A * A).trace =
      ∑ i, ∑ j, w i * w j * sqOverlap (X i) (X j) := by
    unfold A
    rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_projMatrix_mul]
    simp only [smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_assoc]
  have h := frobSq_nonneg (A - 1)
  rw [frobSq_hermitian_eq_trace_sq (hA.sub Matrix.isHermitian_one), sub_mul, mul_sub,
    mul_one, one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, map_sub, map_sub, map_sub, hs, ht,
    RCLike.natCast_re] at h
  have ham : 2 * (∑ i, ∑ j, w i * w j * sqOverlap (X i) (X j)) ≤
      (∑ i, ∑ j, w i ^ 2 * sqOverlap (X i) (X j)) +
      (∑ j, ∑ i, w j ^ 2 * sqOverlap (X j) (X i)) := by
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sqOverlap_comm (X j) (X i)]
    nlinarith only [mul_nonneg (sq_nonneg (w i - w j)) (sqOverlap_nonneg (X i) (X j))]
  conv_rhs => rhs; arg 2; ext i; rw [Finset.mul_sum]
  linarith only [h, ham]

/-- The reciprocal squared row norms of a unit Gram matrix sum to at most the dimension. -/
theorem sum_inv_row_energy_le_dimension {X : Fin N → EuclideanSpace 𝕜 (Fin d)}
    (hX : IsUnitConfig X) :
    ∑ i, (∑ j, sqOverlap (X i) (X j))⁻¹ ≤ (d : ℝ) := by
  have h := weighted_frame_bound hX (fun i ↦ (∑ j, sqOverlap (X i) (X j))⁻¹)
  have hinv (a : ℝ) : a⁻¹ ^ 2 * a = a⁻¹ := by
    by_cases ha : a = 0
    · simp [ha]
    rw [sq, inv_mul_cancel_right₀ ha]
  simp only [hinv] at h
  linarith

/-- A rational lower bound on the fractional power, with equality only at 0 and 1. -/
private noncomputable def phi (k x : ℝ) : ℝ := (k + 1) * x / (k + x)

private lemma phi_lt_power {k p x : ℝ} (hk : 0 < k)
    (hp : p ≤ 2 * k / (k + 1)) (hx : 0 < x) (hx' : x < 1) :
    phi k x < x ^ (p / 2) := by
  have h1 : 0 < 1 / (k + 1) := by positivity
  have h2 : 1 / (k + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := rpow_one_add_lt_one_add_mul_self (s := x - 1) (by linarith)
    (by linarith) h1 h2
  rw [show 1 + (x - 1) = x by ring,
      show 1 + 1 / (k + 1) * (x - 1) = (k + x) / (k + 1) by field_simp; ring] at h
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_ge hx hx'.le
    (show p / 2 ≤ 1 - 1 / (k + 1) by
      rw [le_div_iff₀ (by positivity : 0 < k + 1)] at hp
      field_simp
      linarith))
  rw [Real.rpow_sub hx, Real.rpow_one, phi, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h' := (lt_div_iff₀ (by positivity : 0 < k + 1)).mp h
  nlinarith only [mul_lt_mul_of_pos_left h' hx]

private lemma phi_le_power {k p x : ℝ} (hk : 0 < k) (hp0 : 0 < p)
    (hp : p ≤ 2 * k / (k + 1)) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    phi k x ≤ x ^ (p / 2) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, phi, mul_zero, zero_div, Real.zero_rpow (by linarith)]
  rcases hx'.eq_or_lt with h' | h'
  · rw [h', phi, mul_one, div_self (by positivity), Real.one_rpow]
  exact (phi_lt_power hk hp h h').le

private lemma phi_add {k x y : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi k (x + y) ≤ phi k x + phi k y := by
  unfold phi
  rw [mul_add, add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

private lemma phi_carry {k x y : ℝ} (hk : 0 < k) (hx : x ≤ 1) (hy : y ≤ 1)
    (hs : 1 ≤ x + y) : 1 + phi k (x + y - 1) ≤ phi k x + phi k y := by
  have hc : 0 ≤ x + y - 1 := by linarith
  have he : ∀ t : ℝ, 0 ≤ t → phi k t = 1 - k * (1 - t) / (k + t) := by
    intro t ht
    unfold phi
    field_simp
    ring
  rw [he _ hc, he x (by linarith), he y (by linarith)]
  have h1 := div_le_div_of_nonneg_left (mul_nonneg hk.le (sub_nonneg.mpr hx))
    (show 0 < k + (x + y - 1) by positivity) (show k + (x + y - 1) ≤ k + x by linarith)
  have h2 := div_le_div_of_nonneg_left (mul_nonneg hk.le (sub_nonneg.mpr hy))
    (show 0 < k + (x + y - 1) by positivity) (show k + (x + y - 1) ≤ k + y by linarith)
  rw [show k * (1 - (x + y - 1)) = k * (1 - x) + k * (1 - y) by ring, add_div]
  linarith

/-- Compress a row to ones and at most one fractional entry, preserving its sum. -/
private lemma compress_row {k : ℝ} (hk : 0 < k) {ι : Type*} (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) (S : Finset ι) :
    ∃ (m : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ ∑ i ∈ S, x i = m + t ∧
      (m : ℝ) + phi k t ≤ ∑ i ∈ S, phi k (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, zero_le_one, by simp, by simp [phi]⟩
  | insert i S hi ih =>
    obtain ⟨m, t, ht, ht', he, hb⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, he]
    rcases le_total (x i + t) 1 with h | h
    · exact ⟨m, x i + t, add_nonneg (hx i) ht, h, by ring,
        by linarith [phi_add hk (hx i) ht]⟩
    · exact ⟨m+1, x i + t - 1, by linarith, by linarith [hx' i],
        by push_cast; ring, by push_cast; linarith [phi_carry hk (hx' i) ht' h]⟩

private lemma row_estimate {k : ℕ} (hk : 0 < k) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hx' : ∀ i, x i ≤ 1) (hr : 0 < ∑ i, x i) :
    2 * (k : ℝ) + 1 - k * (k + 1 : ℝ) * (∑ i, x i)⁻¹ ≤ ∑ i, phi k (x i) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨m, t, ht, ht', he, hb⟩ := compress_row hk' x hx hx' Finset.univ
  refine le_trans ?_ hb
  rw [he] at hr ⊢
  rw [← div_eq_mul_inv, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hr]
  have hp0 : 0 ≤ phi k t := by unfold phi; positivity
  have hp1 : phi k t ≤ 1 := by
    unfold phi
    rw [div_le_one (by positivity)]
    nlinarith
  have hp : phi k t * (k + t : ℝ) = (k + 1 : ℝ) * t := by
    rw [phi, div_mul_cancel₀ _ (by positivity)]
  have hsign : 0 ≤ ((m : ℝ) - k) * (m - (k : ℝ) - 1 + t + phi k t) := by
    rcases lt_trichotomy m k with hm | hm | hm
    · have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp [hm]
    · have hmk : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith only [hp, hsign]

/-- Linear formula on the entire closed cardinality interval `[kd, (k+1)d]`. -/
lemma balancedEnergy_linear {k : ℕ} (hd : 0 < d)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d) :
    balancedEnergy d N = (2 * (k : ℝ) + 1) * N - k * (k + 1 : ℝ) * d := by
  have he : (d : ℝ) * (N / d : ℕ) + (N % d : ℕ) = N := by
    exact_mod_cast Nat.div_add_mod N d
  unfold balancedEnergy balancedEnergyNat
  push_cast [Nat.cast_sub (Nat.mod_lt N hd).le]
  rcases hu.eq_or_lt with h | h
  · subst N
    rw [Nat.mul_div_cancel _ hd, Nat.mul_mod_left]
    push_cast
    ring
  · have hq : N / d = k := by
      have := (Nat.le_div_iff_mul_le hd).mpr hl
      have := (Nat.div_lt_iff_lt_mul hd).mpr h
      omega
    rw [hq] at he ⊢
    rw [← he]
    ring

private lemma rational_energy_bound {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    balancedEnergy d N ≤ ∑ i, ∑ j, phi k (sqOverlap (X i) (X j)) := by
  rw [balancedEnergy_linear hd hl hu]
  have hw := sum_inv_row_energy_le_dimension hX
  calc
    _ ≤ (2 * (k : ℝ) + 1) * N -
        k * (k + 1 : ℝ) * ∑ i, (∑ j, sqOverlap (X i) (X j))⁻¹ := by gcongr
    _ = ∑ i, (2 * (k : ℝ) + 1 - k * (k + 1 : ℝ) *
        (∑ j, sqOverlap (X i) (X j))⁻¹) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, mul_comm (N : ℝ)]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ ↦ row_estimate hk _
        (fun j ↦ sqOverlap_nonneg (X i) (X j)) (fun j ↦ sqOverlap_le_one (hX i) (hX j)) ?_
      refine Finset.sum_pos' (fun j _ ↦ sqOverlap_nonneg _ _) ⟨i, Finset.mem_univ _, ?_⟩
      rw [sqOverlap_self (hX i)]
      norm_num

/-- A lower bound by a kernel strictly below the power on the open unit interval forces
every minimizing configuration to have only zero and unit squared overlaps. -/
lemma optimality_of_strict_minorant (hd : 0 < d) {p : ℝ} (hp0 : 0 < p)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) {f : ℝ → ℝ}
    (hb : balancedEnergy d N ≤ ∑ i, ∑ j, f (sqOverlap (X i) (X j)))
    (hle : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ t ^ (p / 2))
    (hlt : ∀ t : ℝ, 0 < t → t < 1 → f t < t ^ (p / 2)) :
    balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X) := by
  by_cases h : overlapDefect X = 0
  · exact zero_defect_energy_ge_balanced_and_eq_iff hd hp0 hX h
  rw [overlapDefect_eq_zero_iff hX] at h
  push Not at h
  obtain ⟨i, j, h0, h1⟩ := h
  have hstrict : balancedEnergy d N < framePotential p X := by
    rw [framePotential_eq_sum_sqOverlap_rpow]
    have hterm := fun (a b : Fin N) ↦ hle _ (sqOverlap_nonneg _ _)
      (sqOverlap_le_one (hX a) (hX b))
    refine lt_of_le_of_lt hb ?_
    refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b)
      ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ ↦ hterm i b)
        ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact hlt _ (lt_of_le_of_ne (sqOverlap_nonneg _ _) h0.symm)
      (lt_of_le_of_ne (sqOverlap_le_one (hX i) (hX j)) h1)
  exact ⟨hstrict.le, fun he ↦ (hstrict.ne' he).elim, framePotential_of_isBalancedRepeatedBasis hd hp0⟩

/-- At every quotient `k ≥ 1`, balanced repetitions uniquely minimize throughout
`0 < p ≤ 2k/(k+1)`, uniformly in the dimension and remainder, including the endpoint. -/
theorem repeated_basis_optimality_of_quotient_aux {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hl : k * d ≤ N) (hu : N ≤ (k + 1) * d) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 2 * (k : ℝ) / (k + 1))
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    balancedEnergy d N ≤ framePotential p X ∧
      (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact optimality_of_strict_minorant hd hp0 hX (rational_energy_bound hd hk hl hu hX)
    (fun _ ↦ phi_le_power hk' hp0 hp) (fun _ ↦ phi_lt_power hk' hp)

end TruthMines.Results.RepeatedFrameMinimizers
