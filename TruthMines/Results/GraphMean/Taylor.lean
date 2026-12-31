module

public import TruthMines.Results.GraphMean.Window

/-!
# Scaled Taylor coefficients of a binary square
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

abbrev Square (k : ℕ) := Fin k × Fin k
abbrev Pattern (k : ℕ) := Square k → Bool

def block (P : Pattern k) (z v : ℂ) :=
  ∑ x : Square k, (bit (P x):ℂ)*z^x.1.val*v^x.2.val

def weight (δ : ℝ) (x i : ℕ) := (x.choose i:ℝ)*δ^i

def moment (P : Pattern k) (δ : ℝ) (i j : ℕ) :=
  ∑ x : Square k, bit (P x)*weight δ x.1.val i*weight δ x.2.val j

lemma weight_nonneg (hδ : 0 ≤ δ) (x i : ℕ) : 0 ≤ weight δ x i := by
  unfold weight
  positivity

lemma bit_bounds (u : Bool) : 0 ≤ bit u ∧ bit u ≤ 1 := by cases u <;> simp [bit]

lemma moment_nonneg (P : Pattern k) (hδ : 0 ≤ δ) (i j : ℕ) : 0 ≤ moment P δ i j :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (bit_bounds _).1 (weight_nonneg hδ _ _))
    (weight_nonneg hδ _ _)

lemma weight_expansion (δ : ℝ) (z : ℂ) (x : Fin k) :
    (1+δ*z)^x.val = ∑ i : Fin k, (weight δ x.val i.val:ℂ)*z^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (weight δ x.val i:ℂ)*z^i),add_comm,add_pow]
  trans ∑ i ∈ range (x.val+1), (weight δ x.val i:ℂ)*z^i
  · refine sum_congr rfl fun i _ => ?_
    simp only [one_pow,mul_one,weight,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow,mul_pow]
    ring
  exact sum_subset (range_mono x.isLt) fun i _ hi => by
    simp [weight,Nat.choose_eq_zero_of_lt (by simp at hi; omega : x.val < i)]

lemma taylor (P : Pattern k) (δ : ℝ) (z v : ℂ) :
    block P (1+δ*z) (1+δ*v) =
      ∑ a : Square k, (moment P δ a.1.val a.2.val:ℂ)*z^a.1.val*v^a.2.val := by
  simp only [moment,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [weight_expansion,weight_expansion,Fintype.sum_prod_type,mul_assoc,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

lemma weight_bound {x' : ℕ} (hδ : 0 ≤ δ) (hx : x' < k) (i : ℕ) :
    weight δ x' i ≤ exp (k*δ) := by
  have he : weight δ x' i ≤ (δ+1)^x' := by
    by_cases hi : i ≤ x'
    · rw [add_pow]
      have h := single_le_sum (f := fun m => δ^m * (1:ℝ)^(x'-m) * x'.choose m)
        (fun m _ => by positivity) (mem_range.mpr (show i < x'+1 by omega))
      simpa only [one_pow,mul_one,weight,mul_comm] using h
    simp [weight,Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
    positivity
  refine he.trans ((pow_le_pow_left₀ (by positivity) (add_one_le_exp δ) x').trans ?_)
  rw [← exp_nat_mul,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx.le) hδ

lemma moment_bound (P : Pattern k) (hδ : 0 ≤ δ) (i j : ℕ) :
    moment P δ i j ≤ (k:ℝ)^2 * exp (2*k*δ) := by
  trans ∑ _ : Square k, exp (k*δ)*exp (k*δ)
  · refine sum_le_sum fun x _ => mul_le_mul ?_ (weight_bound hδ x.2.isLt j)
      (weight_nonneg hδ _ _) (exp_pos _).le
    exact (mul_le_of_le_one_left (weight_nonneg hδ _ _) (bit_bounds _).2).trans
      (weight_bound hδ x.1.isLt i)
  simp only [sum_const,card_univ,Square,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,← exp_add,show (k:ℝ)*δ+k*δ = 2*k*δ by ring,sq,le_refl]

end

end TruthMines.Results.GraphMean
