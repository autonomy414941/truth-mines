module

public import TruthMines.Results.SpherePackingArc.Shift

/-!
# Shifted kernels on pairs

A shifted Gaussian has bounded row and column sums. Cauchy–Schwarz in
the inner indices therefore leaves one ordinary Gaussian quadratic form.
-/

@[expose] public section
noncomputable section
open Real

namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private lemma weighted_sq {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) {B : ℝ}
    (hrow : ∀ i, ∑ j, k i j ≤ B) (u : ι → ℝ) :
    (∑ a : ι × ι, (u a.1 * √(k a.1 a.2)) ^ 2) ≤ B * ∑ i, u i ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [mul_pow, Real.sq_sqrt (hk i _), ← Finset.mul_sum]
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)

private lemma schur {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, k i j ≤ B) (hcol : ∀ j, ∑ i, k i j ≤ B) (u v : ι → ℝ) :
    (∑ i, ∑ j, u i * v j * k i j) ≤ B * √(∑ i, u i ^ 2) * √(∑ j, v j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : ι × ι => u a.1 * √(k a.1 a.2)) (fun a => v a.2 * √(k a.1 a.2))
  have hv : (∑ a : ι × ι, (v a.2 * √(k a.1 a.2)) ^ 2) ≤ B * ∑ j, v j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [Fintype.sum_prod_type] using weighted_sq
      (k := fun j i => k i j) (fun j i => hk i j) hcol v
  have he : (∑ a : ι × ι, u a.1 * √(k a.1 a.2) * (v a.2 * √(k a.1 a.2))) =
      ∑ i, ∑ j, u i * v j * k i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hk i j)]
  rw [he] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ?_
  have hnn (g : ι → ℝ) : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [mul_pow, mul_pow, Real.sq_sqrt (hnn v), Real.sq_sqrt (hnn u)]
  refine (mul_le_mul (weighted_sq hk hrow u) hv (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hB (hnn u))).trans ?_
  exact le_of_eq (by ring)

def diff (X : ι → E) (a : ι × ι) : E := X a.1 - X a.2

def coeff (X : ι → E) (l : ℝ) (a : ι × ι) : ℝ := gauss (l/2) (diff X a)

def endpoint (X : ι → E) (l c t : ℝ) (a b : ι × ι) : ℝ :=
  coeff X l a * coeff X l b * (gauss c (diff X a - diff X b) * gauss t (X a.1 - X b.1))

variable [InnerProductSpace ℝ E]

private lemma inner_indices (X : ι → E) (m : ℕ) {c : ℝ} (hc : 2 ≤ c)
    (l t : ℝ) (i j : ι) :
    (∑ k, ∑ h, endpoint X l c t (i,k) (j,h)) ≤
    2 * control X m *
      (√(∑ k, coeff X l (i,k) ^ 2) * √(∑ h, coeff X l (j,h) ^ 2) * gauss t (X i - X j)) := by
  let K := fun k h => gauss c (diff X (i,k) - diff X (j,h))
  have hrow (k : ι) : ∑ h, K k h ≤ 2 * control X m := by
    have H := shifted X m hc (X j - diff X (i,k))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) H
    dsimp [K, diff]
    congr 1
    abel
  have hcol (h : ι) : ∑ k, K k h ≤ 2 * control X m := by
    have H := shifted X m hc (X i - diff X (j,h))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) H
    dsimp [K, diff]
    rw [← gauss_neg c (X k - _)]
    congr 1
    abel
  have hM := control_pos X m
  have hs := schur (k := K) (fun _ _ => (gauss_pos _ _).le) (by positivity) hrow hcol
    (fun k => coeff X l (i,k)) (fun h => coeff X l (j,h))
  conv_rhs => rw [← mul_assoc, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (gauss_pos t (X i - X j)).le)
  simp only [Finset.sum_mul, endpoint, K, mul_assoc, le_refl]

/-- Collapse the two pair-indexed sums without a loss in the number of translates. -/
lemma endpoint_le (X : ι → E) (m : ℕ) {l c t : ℝ} (hc : 2 ≤ c) (hl : 0 < l) (ht : 0 < t) :
    (∑ a, ∑ b, endpoint X l c t a b) ≤ 2 * control X m *
      (control X m * (1 + t⁻¹ ^ m) * (control X m * (1 + l⁻¹ ^ m) * Fintype.card ι)) := by
  let r (i : ι) := √(∑ k, coeff X l (i,k) ^ 2)
  have hr (i : ι) : 0 ≤ r i := Real.sqrt_nonneg _
  have hM := control_pos X m
  calc
    _ ≤ 2 * control X m * energy X t r := by
      simp only [Fintype.sum_prod_type, energy, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => inner_indices X m hc l t i j
    _ ≤ 2 * control X m * (control X m * (1 + t⁻¹ ^ m) * ∑ i, r i ^ 2) :=
      mul_le_mul_of_nonneg_left (energy_le X m ht hr) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (le_of_eq ?_) (energy_one_le X m hl)
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold r
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [coeff, gauss_sq, diff, show 2 * (l/2) = l by ring]

end SpherePackingArc
