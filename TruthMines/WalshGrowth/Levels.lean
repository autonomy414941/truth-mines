module

public import TruthMines.WalshGrowth.Cube
public import TruthMines.WalshGrowth.Bernstein

/-!
# Bounds on homogeneous parts
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι : Type*} {U : Finset ι} {a : Finset ι → ℝ} {d : ℕ}

def part (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ) (k : ℕ) :=
  ∑ S ∈ U.powerset with S.card = k, a S * ∏ i ∈ S, x i

theorem part_one (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ) :
    part U a x 1 = ∑ i ∈ U, a {i} * x i := by
  symm
  unfold part
  refine sum_bij (fun i _ => {i}) ?_ ?_ ?_ ?_
  · intro i hi; simp [hi]
  · intro i _ j _ h; simpa using h
  · intro S h
    obtain ⟨hs, hc⟩ := mem_filter.mp h
    obtain ⟨i, rfl⟩ := card_eq_one.mp hc
    exact ⟨i, mem_powerset.mp hs (mem_singleton_self _), rfl⟩
  · simp

theorem part_bound (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d)
    {x : ι → ℝ} (hx : ∀ i ∈ U, |x i| ≤ 1) (k : ℕ) :
    |part U a x k| ≤ exp 2 * (d:ℝ)^k := by
  let c (S : Finset ι) := ((a S * ∏ i ∈ S, x i : ℝ) : ℂ)
  let A := U.powerset.filter fun S => a S ≠ 0
  have hc : ∀ S ∈ A, S.card ≤ d := by
    intro S h
    obtain ⟨hs, ha⟩ := mem_filter.mp h
    exact le_of_not_gt (fun h => ha (he S hs h))
  have hf (w : Finset ι → ℂ) : ∑ S ∈ A, c S * w S = ∑ S ∈ U.powerset, c S * w S := by
    apply sum_subset (filter_subset _ _)
    intro S hs hn
    simp [c, show a S = 0 by simpa [A, hs] using hn]
  have hbound (t : ℝ) (ht : |t| ≤ 1) : ‖∑ S ∈ A, c S * (t:ℂ)^S.card‖ ≤ 1 := by
    let y (i : ι) := if i ∈ U then t*x i else 0
    have hy : ∀ i, |y i| ≤ 1 := by
      intro i
      unfold y
      split
      · rw [abs_mul]; exact (mul_le_mul ht (hx i ‹_›) (abs_nonneg _) zero_le_one).trans (by norm_num)
      · norm_num
    have hh : (∑ S ∈ A, c S * (t:ℂ)^S.card) = (poly U a y : ℂ) := by
      rw [hf (fun S => (t:ℂ)^S.card), poly, Complex.ofReal_sum]
      refine sum_congr rfl fun S hS => ?_
      have hy' : ∏ i ∈ S, y i = t^S.card * ∏ i ∈ S, x i := by
        rw [prod_congr (s₁ := S) (f := y) (g := fun i => t*x i) rfl
          (fun i hi => ite_eq_left (mem_powerset.mp hS hi)), prod_mul_distrib, prod_const]
      unfold c
      rw [hy']
      push_cast
      ring
    rw [hh, Complex.norm_real, Real.norm_eq_abs]
    exact hb y hy
  have hh := interior_coeff A c card hd hc hbound k
  have eq : ∑ S ∈ A with S.card = k, c S = (part U a x k : ℂ) := by
    rw [part, Complex.ofReal_sum]
    apply sum_subset (filter_subset_filter _ (filter_subset _ _))
    intro S hs hn
    obtain ⟨hs, hk⟩ := mem_filter.mp hs
    simp [c, show a S = 0 by simpa [A, hs, hk] using hn]
  rwa [eq, Complex.norm_real, Real.norm_eq_abs] at hh

theorem first_bound (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d) :
    ∑ i ∈ U, |a {i}| ≤ exp 2 * d := by
  let x (i : ι) : ℝ := if 0 ≤ a {i} then 1 else -1
  have hx : ∀ i ∈ U, |x i| ≤ 1 := by intro i _; unfold x; split <;> norm_num
  have ha (i : ι) : a {i} * x i = |a {i}| := by
    unfold x
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (not_le.mp ‹_›)]
  have hh := part_bound hd hb he hx 1
  simpa only [part_one, ha, pow_one] using (le_abs_self _).trans hh

def along (U : Finset ι) (a : Finset ι → ℝ) (x : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ S ∈ U.powerset, (a S : ℂ) * ∏ i ∈ S, z * (x i : ℂ)

theorem along_parts (he : Deg U a d) (x : ι → ℝ) (z : ℂ) :
    along U a x z = ∑ k ∈ range (d+1), (part U a x k : ℂ) * z^k := by
  simp only [part, Complex.ofReal_sum, sum_mul, sum_filter, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [sum_comm]
  unfold along
  refine sum_congr rfl fun S hs => ?_
  rw [sum_ite_eq, prod_mul_distrib, prod_const]
  by_cases hk : S.card ≤ d
  · rw [ite_eq_left (mem_range.mpr (by omega))]
    push_cast
    ring
  · simp [he _ hs (not_le.mp hk)]

theorem part_scaled (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d)
    {x : ι → ℝ} {m : ℝ} (hm : 0 ≤ m) (hx : ∀ i ∈ U, |x i| ≤ m)
    (k : ℕ) : |part U a x k| ≤ exp 2 * ((d:ℝ)*m)^k := by
  let y (i : ι) := x i / m
  have hy : ∀ i ∈ U, |y i| ≤ 1 := by
    intro i hi
    rcases hm.eq_or_lt with h | h
    · simp [y, ← h]
    rw [show y i = x i / m from rfl, abs_div, abs_of_pos h]
    exact (div_le_one h).mpr (hx i hi)
  have heq : part U a x k = part U a y k * m^k := by
    unfold part
    rw [sum_mul]
    refine sum_congr rfl fun S hs => ?_
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    have hx' (i : ι) (hi : i ∈ S) : x i = y i * m := by
      rcases hm.eq_or_lt with h | h
      · have h0 := abs_nonpos_iff.mp ((hx i (mem_powerset.mp hs hi)).trans h.ge)
        simp [y, h0]
      exact (div_mul_cancel₀ _ h.ne').symm
    rw [prod_congr rfl hx', prod_mul_distrib, prod_const, he, mul_assoc]
  rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hm k), mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (part_bound hd hb he hy k) (pow_nonneg hm k)

end TruthMines.WalshGrowth
