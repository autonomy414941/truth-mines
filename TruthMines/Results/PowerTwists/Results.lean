module

public import TruthMines.Results.PowerTwists.Order
public import TruthMines.Results.PowerTwists.Degree

/-!
# Rational points on power twists of superelliptic curves

The two-sided estimate in `order_of_growth` gives the order of growth
predicted in §11 of Granville's paper when the power divides the degree.
Here we compare with that scale on both sides of the divisibility
condition, and spell out a case with three competing denominator scales.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} {m : ℕ}

/-- Under the usual divisibility assumption in §11, the count is of
order D^(2/r). This leaves the asymptotic constant undetermined. -/
theorem divisible_degree (hf : (F.map (algebraMap ℤ ℚ)).Separable) (hm : 3 ≤ m)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) (hd : m ∣ F.natDegree) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(2/(F.natDegree:ℝ)) ≤ (#(twists F m D):ℝ) ∧
      (#(twists F m D):ℝ) ≤ C * D^(2/(F.natDegree:ℝ)) := by
  have hr : 0 < F.natDegree := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hg)
  obtain ⟨ha,hb⟩ := (degree_comparison (by omega : 0 < m) hr).1 hd
  simpa only [ha,hb,pow_zero,mul_one] using order_of_growth hf hm hg

/-- If m does not divide the degree, the ratio to D^(2/r) tends to zero
even when several denominator scales contribute logarithmic factors. -/
theorem nondivisible_degree (hf : (F.map (algebraMap ℤ ℚ)).Separable) (hm : 3 ≤ m)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) (hd : ¬m ∣ F.natDegree) :
    Tendsto (fun D : ℝ => (#(twists F m D):ℝ) / D^(2/(F.natDegree:ℝ))) atTop (𝓝 0) := by
  have hr : 0 < F.natDegree := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hg)
  have he := (degree_comparison (by omega : 0 < m) hr).2 hd
  obtain ⟨_,C,_,_,h⟩ := order_of_growth hf hm hg
  have ht := ((isLittleO_log_rpow_rpow_atTop (logarithms m F.natDegree)
    (sub_pos.mpr he)).tendsto_div_nhds_zero).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with D hD
    positivity
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with D h₁ hD
  apply (div_le_div_of_nonneg_right h₁.2 (by positivity)).trans_eq
  rw [rpow_sub hD,rpow_natCast,div_div_eq_mul_div]
  ring

/-- For every separable quartic, the number of signed cube-free twists
with a nontrivial affine rational point is of order D^(1/3) (log D)^2. -/
theorem cubic_quartic (hf : (F.map (algebraMap ℤ ℚ)).Separable) (hr : F.natDegree = 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(1/3:ℝ) * (log D)^2 ≤ (#(twists F 3 D):ℝ) ∧
      (#(twists F 3 D):ℝ) ≤ C * D^(1/3:ℝ) * (log D)^2 := by
  have hg : F.natDegree + 3 + Nat.gcd 3 F.natDegree < 3*F.natDegree := by rw [hr]; decide
  simpa only [hr,quartic_ratios.1,quartic_ratios.2] using order_of_growth hf le_rfl hg

end PowerTwists
