module

public import TruthMines.Results.CMLehmer.Positive

/-!
# A geometric progression at all places

Compare all the pairs among the first m powers. Ignore any
quotient with a power collision, since such a quotient cannot
be positive and different from one at a complex embedding.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

variable {m : ℕ}

def allowance (m : ℕ) := (m:ℝ)*(1 + log (m+1:ℝ))

lemma allowance_nonneg (m : ℕ) : 0 ≤ allowance m :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))))

def test (y : A) (m : ℕ) : Emb A → ℝ :=
  if Function.Injective (fun i : ℕ ↦ y^i) then
    fun v ↦ v.arch (allowance m) +
      (∑ i ∈ range m, ∑ j ∈ range m, charge (y^i) (y^j) v)
  else fun _ ↦ 0

lemma test_light (y : A) (m : ℕ) : light (test y m) := by
  unfold test
  split
  · exact (light_arch _).add (light_sum fun _ _ ↦ light_sum fun _ _ ↦ charge_light _ _)
  · exact light_zero

lemma test_nonneg (y : A) (hm : 0 < m) (v : Emb A) : 0 ≤ test y m v := by
  unfold test
  split
  case isFalse => exact le_rfl
  case isTrue h =>
    suffices H : -v.arch (allowance m) ≤ ∑ i ∈ range m, ∑ j ∈ range m, pair (y^i) (y^j) v by
      exact neg_le_iff_add_nonneg'.mp (H.trans
        (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
          (le_add_of_nonneg_right (spread_nonneg _ _)).trans
            (le_add_of_nonneg_right (spread_nonneg _ _))))
    by_cases hv : v.base = none
    · obtain ⟨q,σ⟩ := v
      change q = none at hv
      subst q
      have H := joint_bound σ (s := range m) (by rwa [card_range])
        _ h.injOn
      rw [card_range,neg_mul] at H
      rw [arch,ite_eq_left rfl]
      exact H
    · rw [arch,ite_eq_right hv,neg_zero]
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pair_finite _ _ hv

lemma mean_test (y : A) (m : ℕ) :
    mean A (test y m) ≤ allowance m + 6*(m:ℝ)^3*height y := by
  unfold test
  split
  case isFalse =>
    rw [show (fun _ : Emb A ↦ (0:ℝ)) = 0 from rfl,map_zero]
    exact add_nonneg (allowance_nonneg m) (mul_nonneg (by positivity) (height_nonneg y))
  case isTrue =>
    simp only [mean_add,mean_arch,mean_sum,mean_charge,height_pow]
    have H := sum_le_sum (s := range m) (fun i hi ↦
      sum_le_sum (s := range m) (fun j hj ↦
        show 3*((i:ℝ)*height y + j*height y) ≤ 6*m*height y by
          have h (k) (hk : k ∈ range m) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (mem_range.mp hk).le) (height_nonneg y)
          linarith [h i hi,h j hj]))
    simp only [sum_const,card_range,nsmul_eq_mul] at H
    linarith

lemma test_positive (σ : A →+* ℂ) {a : ℝ} (ha : 0 < a) (hne : a ≠ 1)
    (hy : σ y = (a:ℂ)) (m : ℕ) :
    (m:ℝ)*(m-1:ℝ) ≤ test y m ⟨none,σ⟩ := by
  have he (i : ℕ) : σ (y^i) = ((a^i:ℝ):ℂ) := by rw [map_pow,hy,Complex.ofReal_pow]
  have hi : Function.Injective (fun i : ℕ ↦ y^i) := by
    intro i j h
    apply pow_right_injective₀ ha hne
    exact Complex.ofReal_injective ((he i).symm.trans ((congrArg σ h).trans (he j)))
  rw [test,ite_eq_left hi,arch,ite_eq_left rfl]
  refine le_add_of_nonneg_of_le (allowance_nonneg m) ?_
  have h (i) (_ : i ∈ range m) (j) (_ : j ∈ range m) :
      1 - (if i=j then 1 else 0) ≤ charge (y^i) (y^j) ⟨none,σ⟩ := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,sub_self]
      exact add_nonneg (add_nonneg (pair_diag ..) (spread_nonneg ..)) (spread_nonneg ..)
    rw [ite_eq_right h,sub_zero]
    exact positive_charge σ (pow_pos ha i) (pow_pos ha j)
      ((pow_right_injective₀ ha hne).ne h) (he i) (he j)
  have H := sum_le_sum fun i hi ↦ sum_le_sum (h i hi)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,card_range,mul_one] at H
  rw [sum_congr rfl fun i (hi : i ∈ range m) ↦
    ite_eq_left (t := (1:ℝ)) (e := 0) hi,sum_const,nsmul_eq_mul,card_range] at H
  linarith

end TruthMines.Results.CMLehmer
