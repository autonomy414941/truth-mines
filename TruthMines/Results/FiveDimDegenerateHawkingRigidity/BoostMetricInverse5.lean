/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5

@[expose] public noncomputable section

open Finset Matrix
open scoped Real

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Null pair and arbitrary finite angular index, with the true
Gaussian-null boosted metric block form. -/
def nullPairMetric {ι : Type*} (Γ A : ℝ) (b : ι→ℝ) (γ : Matrix ι ι ℝ) :
    Matrix (Option (Option ι)) (Option (Option ι)) ℝ
  | none,none => A
  | none,some none | some none,none => Γ
  | none,some (some j) => b j
  | some (some i),none => b i
  | some none,_ | _,some none => 0
  | some (some i),some (some j) => γ i j

def nullPairInverse {ι : Type*} [Fintype ι] (Γ A : ℝ) (b : ι→ℝ) (η : Matrix ι ι ℝ) :
    Matrix (Option (Option ι)) (Option (Option ι)) ℝ
  | none,some none | some none,none => Γ⁻¹
  | none,_ | _,none => 0
  | some none,some none => ((∑ i,∑ j,b i*η i j*b j)-A)/Γ^2
  | some none,some (some j) => -(∑ i,b i*η i j)/Γ
  | some (some i),some none => -(∑ j,η i j*b j)/Γ
  | some (some i),some (some j) => η i j

/-- Exact inverse, with no small-field expansion and no reliance on a
diagonal angular metric. This block algebra is applied in every
regular angular chart with the global ambient extension at the axes. -/
theorem nullPairMetric_mul_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ A : ℝ} (hΓ : Γ≠0) (b : ι→ℝ) (γ η : Matrix ι ι ℝ)
    (hInv : γ*η=1) :
    nullPairMetric Γ A b γ*nullPairInverse Γ A b η=1 := by
  have hη (i j : ι) : ∑ k,γ i k*η k j=if i=j then 1 else 0 := by
    have h := congr_fun (congr_fun hInv i) j
    simpa [Matrix.mul_apply,Matrix.one_apply] using h
  have hb (i : ι) : ∑ k,γ i k*(∑ j,η k j*b j)=b i := by
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,hη,ite_mul,one_mul,zero_mul]
    simp
  have hsum (f : ι→ℝ) (c : ℝ) :
      (∑ k : ι,f k*(-(∑ j,η k j*b j)/c))=-(∑ k : ι,f k*(∑ j,η k j*b j))/c := by
    rw [←Finset.sum_neg_distrib,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _=>by ring
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none => simp [nullPairMetric,nullPairInverse,hΓ]
    | some j =>
      cases j with
      | none =>
        simp [nullPairMetric,nullPairInverse]
        rw [hsum]
        have he : (∑ k : ι,b k*(∑ j,η k j*b j))=(∑ i,∑ j,b i*η i j*b j) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
        rw [he]
        field_simp [hΓ]
        ring
      | some j =>
        simp [nullPairMetric,nullPairInverse]
        field_simp [hΓ]
        ring
  | some i =>
    cases i with
    | none =>
      cases j with
      | none => simp [nullPairMetric,nullPairInverse]
      | some j =>
        cases j <;> simp [nullPairMetric,nullPairInverse,hΓ]
    | some i =>
      cases j with
      | none => simp [nullPairMetric,nullPairInverse]
      | some j =>
        cases j with
        | none =>
          simp [nullPairMetric,nullPairInverse]
          rw [hsum,hb i]
          ring
        | some j => simpa [nullPairMetric,nullPairInverse,Matrix.one_apply] using hη i j

theorem nullPairMetric_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ A : ℝ} (hΓ : Γ≠0) (b : ι→ℝ) (γ : Matrix ι ι ℝ) (hγ : γ.det≠0) :
    (nullPairMetric Γ A b γ)⁻¹=nullPairInverse Γ A b γ⁻¹ :=
  Matrix.inv_eq_right_inv (nullPairMetric_mul_inverse hΓ b γ γ⁻¹
    (Matrix.mul_nonsing_inv γ (isUnit_iff_ne_zero.mpr hγ)))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
