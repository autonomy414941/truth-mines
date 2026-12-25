module

public import TruthMines.Results.MixedBasisBalance.Kernel

/-!
# Localization and exponential tails

With L = m⁴ the cosine product is exponentially small for points of the box
[-m,m]^k outside the prescribed neighborhood. Beyond the box, the one-dimensional
exponential moments suffice. The exponential error beats the polynomial loss
in the lower bound from translating a popular frequency to zero.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset Real Filter
open scoped BigOperators Classical

variable {k m L : ℕ} {c : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem factor_bound (hm : 0 < (m:ℝ)) (hc : 0 < c)
    (hmc : 1 ≤ m * (2 / π^2 * c^2)) {x : ℝ} (hx : c ≤ |x|) (hxm : |x| ≤ m) :
    |cos (x / m)| ^ (m^4) ≤ exp (-(m:ℝ)) := by
  have ha : |x / m| ≤ 1 := by
    rwa [abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]
  have hb : |cos (x / m)| ≤ exp (-(2 / π^2 * (x / m)^2)) := by
    rw [abs_of_nonneg (cos_nonneg_small ha)]
    refine (Real.cos_le_one_sub_mul_cos_sq (ha.trans (by linarith [Real.two_le_pi]))).trans ?_
    linarith [Real.add_one_le_exp (-(2 / π^2 * (x / m)^2))]
  refine (pow_le_pow_left₀ (abs_nonneg _) hb _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow, mul_neg, neg_le_neg_iff]
  calc
    (m:ℝ) ≤ m * (m * (2 / π^2 * c^2)) := le_mul_of_one_le_right hm.le hmc
    _ ≤ m * (m * (2 / π^2 * |x|^2)) := by gcongr
    _ = _ := by rw [sq_abs]; field_simp

private theorem factor_le_one (L : ℕ) (u : ℝ) : |cos u| ^ L ≤ 1 :=
  pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)

private theorem kernel_le_one (L : ℕ) (m : ℝ) (x : Fin k → ℝ) : kernel L m x ≤ 1 :=
  prod_le_one₀ (fun _ _ => by positivity) (fun _ _ => factor_le_one _ _)

private def tails (x : Fin k → ℝ) := 1 + ∑ i, (exp (x i) + exp (-x i))

private theorem kernel_point (hm : 0 < (m:ℝ)) (hc : 0 < c)
    (hmc : 1 ≤ m * (2 / π^2 * c^2)) (x : Fin k → ℝ) :
    kernel (m^4) m x ≤ (if ∀ i, |x i| < c then (1:ℝ) else 0) +
      exp (-(m:ℝ)) * tails x := by
  have ht : 1 ≤ tails x := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  split_ifs with h
  · exact (kernel_le_one _ _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans ht)))
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [zero_add]
  by_cases hx : |x i| ≤ m
  · refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le ht)
    unfold kernel
    rw [← mul_prod_erase _ _ (mem_univ i)]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (factor_bound hm hc hmc hi hx)
    exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ => factor_le_one _ _
  have hx' : exp m ≤ exp (x i) + exp (-x i) := by
    rcases (le_max_iff.mp (by rw [← abs_eq_max_neg]; exact le_of_not_ge hx :
        (m:ℝ) ≤ max (x i) (-(x i)))) with hxi|hxi
    · exact (Real.exp_le_exp.mpr hxi).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr hxi).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have he : exp m ≤ tails x := by
    refine hx'.trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    exact single_le_sum (f := fun j => exp (x j) + exp (-x j)) (fun _ _ => by positivity)
      (mem_univ i)
  refine (kernel_le_one _ _ _).trans ?_
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), one_mul]
  exact he

private theorem kernel_upper {M : ℝ} (hm : 0 < (m:ℝ)) (hc : 0 < c)
    (hmc : 1 ≤ m * (2 / π^2 * c^2)) (X : Ω → Fin k → ℝ)
    (hX : ∀ i, (𝔼 x, (exp (X x i) + exp (-X x i))) ≤ M) :
    (𝔼 x, kernel (m^4) m (X x)) ≤
      (𝔼 x, if ∀ i, |X x i| < c then (1:ℝ) else 0) + exp (-(m:ℝ)) * (1 + k * M) := by
  refine (expect_le_expect (fun x _ => kernel_point hm hc hmc (X x))).trans ?_
  rw [expect_add_distrib, ← mul_expect]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  unfold tails
  rw [expect_add_distrib, expect_const univ_nonempty, expect_sum_comm]
  exact add_le_add le_rfl (by simpa using sum_le_sum (s := univ) (fun i _ => hX i))

private theorem choose_width (k : ℕ) {C : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ m : ℕ, 1 ≤ (m:ℝ) ∧ 1 ≤ m * (2 / π^2 * c^2) ∧
      exp (-(m:ℝ)) * C ≤ (1 / ((m:ℝ)^4 + 1)^k) / 4 := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4*k)).eventually_lt_const
      (show (0:ℝ) < 1 / (2^k * C * 4) by positivity))
  obtain ⟨m,hm⟩ := exists_nat_gt (max R (max 1 (1 / (2 / π^2 * c^2))))
  obtain ⟨hr,hm'⟩ := max_lt_iff.mp hm
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hm'
  refine ⟨m,h1.le,(div_le_iff₀ (by positivity)).mp h2.le,?_⟩
  have hsmall : (m:ℝ) ^ (4*k) * exp (-(m:ℝ)) < 1 / (2^k * C * 4) := hR _ hr.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (-(m:ℝ)) * C * 4 * (2 * (m:ℝ)^4)^k := by
      have hh : (m:ℝ)^4 + 1 ≤ 2 * (m:ℝ)^4 := by
        linarith [one_le_pow₀ h1.le (n := 4)]
      gcongr
    _ = (m:ℝ) ^ (4*k) * exp (-(m:ℝ)) * (2^k * C * 4) := by
      rw [mul_pow, pow_mul]
      ring
    _ ≤ 1 := (le_div_iff₀ (by positivity)).mp hsmall.le

/-- A bounded range of frequencies and one exponential moment per tail
suffice for a uniform positive lower bound in any fixed open box about 0. -/
theorem localize (k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧
      ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → Fin k → ℝ),
      (∀ i, (𝔼 x, (exp (X x i) + exp (-X x i))) ≤ M) →
      (∀ t : Fin k → ℝ, (∀ i, |t i| ≤ T) → -δ ≤ 𝔼 x, cos (∑ i, t i * X x i)) →
      δ ≤ 𝔼 x, if ∀ i, |X x i| < c then (1:ℝ) else 0 := by
  obtain ⟨m,hm,hmc,he⟩ := choose_width k (show 0 < 1 + k * M by positivity) hc
  have hm' : (0:ℝ) < m := zero_lt_one.trans_le hm
  let δ := (1 / (((m^4 : ℕ):ℝ) + 1)^k) / 4
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨2 * ((m^4 : ℕ):ℝ),δ,by push_cast; positivity,hδ,?_⟩
  intro Ω _ _ X hX h
  have hlo := kernel_lower (L := m^4) hm hδ.le X h
  have hhi := kernel_upper hm' hc hmc X hX
  have herr : exp (-(m:ℝ)) * (1 + k * M) ≤ δ := by simpa [δ] using he
  unfold δ at *
  linarith

end TruthMines.Results.MixedBasisBalance
