module

public import TruthMines.Results.Cobham.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric lower bounds and an intrinsic growth criterion
-/

public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Filter

variable {A : Type} [Fintype A] {σ : A → List A} {a : A}

omit [Fintype A] in
theorem exponential_of_stride {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 < r)
    (C : ℝ) (h : ∀ n : ℕ, r ^ n ≤ (len σ a (n*m) : ℝ) * C) : Exponential σ a := by
  obtain ⟨c,hc,hcr⟩ := exists_between hr
  have hc' : 0 < c := zero_lt_one.trans hc
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc').mpr hcr)
  let t := c ^ (m : ℝ)⁻¹
  have he : t ^ m = c := Real.rpow_inv_natCast_pow hc'.le hm.ne'
  refine ⟨t,Real.one_lt_rpow hc (by positivity),frequently_atTop.mpr ?_⟩
  intro k
  obtain ⟨n,hk,hn⟩ := ((eventually_ge_atTop k).and (ht.eventually (eventually_gt_atTop C))).exists
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  refine ⟨n*m,hk.trans (Nat.le_mul_of_pos_right _ hm),?_⟩
  conv_lhs => rw [Nat.mul_comm,pow_mul,he]
  have hC : 0 < C := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (h n)) (by positivity)
  exact (lt_of_mul_lt_mul_left ((hn.trans_le (h n)).trans_eq (mul_comm _ _)) hC.le).le

/-- A finite combinatorial criterion. No Perron eigenvector is needed. -/
theorem exponential_iff : Exponential σ a ↔ ∃ b, Reach σ a b ∧ Branch σ b := by
  refine ⟨Exponential.branch,?_⟩
  rintro ⟨b,hr,hb⟩
  obtain ⟨m,hm,hd⟩ := hb.replicates
  obtain ⟨C,hC⟩ := hr.compare
  apply exponential_of_stride hm (by norm_num : (1:ℝ) < 2) C
  intro n
  have hu := double_many hd 0 n
  rw [len_zero,mul_one,zero_add] at hu
  exact_mod_cast hu.trans (hC (n*m))

end TruthMines.Cobham.Morphism
