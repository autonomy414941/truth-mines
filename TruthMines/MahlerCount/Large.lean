module

public import TruthMines.MahlerCount.Roots

/-!
# Separating the roots on one radial scale
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries


variable {d : ℕ} (z : Fin d → ℂ) (S : ℕ)

def large : Finset (Fin d) := univ.filter (fun i => (S : ℝ) < ‖z i‖ ^ d)
def folded (i : Fin d) : ℂ :=
  if i ∈ large z S then conj (z i)⁻¹ else z i
def mask : Series := ∏ i ∈ large z S, discFactor (z i)⁻¹

variable {S}

theorem large_gt (hS : 1 ≤ S) {i : Fin d} (hi : i ∈ large z S) : 1 < ‖z i‖ := by
  by_contra! h
  have hh : (1:ℝ) ≤ S := by exact_mod_cast hS
  exact ((mem_filter.mp hi).2).not_ge ((pow_le_one₀ (norm_nonneg _) h).trans hh)

theorem large_inv (hS : 1 ≤ S) {i : Fin d} (hi : i ∈ large z S) :
    ‖(z i)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (large_gt z hS hi).le

theorem mask_contractive (hS : 1 ≤ S) : Contractive (mask z S) :=
  Contractive.prod _ _ fun _ hi => contractive_discFactor (large_inv z hS hi)

theorem mask_lower {T : ℝ} (hT : ∏ i, max 1 ‖z i‖ ≤ T) (hS : 1 ≤ S) :
    1 ≤ T * ‖constantCoeff (mask z S)‖ := by
  have hp : (∏ i ∈ large z S, ‖z i‖) ≤ T := by
    refine le_trans ?_ hT
    exact prod_le_prod_of_subset_of_one_le₀ (f := fun i => max 1 ‖z i‖) (subset_univ (large z S))
      (fun i _ => le_trans zero_le_one (le_max_left ..))
      (fun i _ _ => le_max_left 1 ‖z i‖) |>.trans' (prod_le_prod₀
        (fun i _ => norm_nonneg (z i)) fun i _ => le_max_right 1 _)
  have hn : ∀ i ∈ large z S, ‖z i‖ ≠ 0 :=
    fun i hi => (zero_lt_one.trans (large_gt z hS hi)).ne'
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (norm_nonneg (constantCoeff (mask z S))))
  simp only [mask, map_prod, constant_discFactor, norm_prod, norm_inv, ← prod_mul_distrib]
  exact one_le_prod₀ fun i hi => by rw [mul_inv_cancel₀ (hn i hi)]

theorem folded_bound (hS : 1 ≤ S) (i : Fin d) (k : ℕ) (hk : k ≤ d) :
    ‖folded z S i‖ ^ k ≤ S := by
  have h : (1 : ℝ) ≤ S := by exact_mod_cast hS
  by_cases hi : i ∈ large z S
  · rw [folded, ite_eq_left hi, RCLike.norm_conj]
    exact (pow_le_one₀ (norm_nonneg _) (large_inv z hS hi)).trans h
  · rw [folded, ite_eq_right hi]
    by_cases hz : 1 ≤ ‖z i‖
    · exact (pow_le_pow_right₀ hz hk).trans (not_lt.mp fun hlt =>
        hi (mem_filter.mpr ⟨mem_univ _, hlt⟩))
    exact (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hz)).trans h

theorem mask_log (hS : 1 ≤ S) :
    mask z S * (powers z - powers (folded z S)) = -euler (mask z S) := by
  have hsum : powers z - powers (folded z S) =
      ∑ i ∈ large z S, (moment (z i) - moment (conj (z i)⁻¹)) := by
    rw [powers, powers, ← sum_sub_distrib]
    refine (sum_subset (subset_univ (large z S)) ?_).symm.trans ?_
    · intro i _ hi
      simp [folded, hi]
    · exact sum_congr rfl fun i hi => by rw [folded, ite_eq_left hi]
  rw [hsum]
  exact euler_prod _ _ _ (fun i hi => discFactor_log
    (norm_pos_iff.mp (zero_lt_one.trans (large_gt z hS hi))))

theorem residual_energy (hS : 1 ≤ S) (W : Series) (M : ℝ)
    (hw : energy d (powers (folded z S) - W) ≤ M) :
    energy d (mask z S * (powers z - W)) ≤ 2*M + 2*(d:ℝ)^2 := by
  have hb := mask_contractive z hS
  rw [show mask z S * (powers z - W) =
        mask z S * (powers (folded z S) - W) - euler (mask z S) by
        linear_combination mask_log z hS]
  exact (energy_sub ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hb _ _).trans hw) (by norm_num))
    (mul_le_mul_of_nonneg_left (hb.euler_le _) (by norm_num)))

end TruthMines.MahlerCount
