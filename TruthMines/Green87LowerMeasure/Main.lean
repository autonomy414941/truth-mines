module

public import TruthMines.Green87LowerMeasure.Kernel

/-!
Quantitative support of the lower factor. The sole limiting input in the final
theorem is the convergence of the explicit cosine coefficients, as provided
by Green–Sawhney, Proposition 15.6. The kernel bound `coeff_lower` holds
unconditionally at each finite cutoff and every sufficiently long horizon.
-/

@[expose] public section

noncomputable section
namespace Green87
open Finset Real Filter
open scoped Topology

/-- The exponent in (15.24). -/
def exponent : ℝ := -log (log 2) / log 2

lemma exponent_le : exponent ≤ 1 := by
  have hl : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1 / 2) hl
  rw [one_div, Real.log_inv] at h
  rw [exponent, div_le_iff₀ log2pos]
  linarith

/-- Distinct differences with strictly positive real Fourier coefficient. -/
def modes (C : ℤ → ℝ) (s : Finset ℤ) : Finset ℤ :=
  ((s ×ˢ s).image (fun z => z.1-z.2)).filter (fun k => 0 < C k)

private lemma modes_upper (C : ℤ → ℝ) (hC : ∀ k, C k ≤ C 0) (s : Finset ℤ) :
    ∑ z ∈ s ×ˢ s, C (z.1-z.2) ≤ (s.card:ℝ) * ((modes C s).card * C 0) := by
  rw [sum_product, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  let T := s.filter (fun j => 0 < C (i-j))
  have sub : T.image (i - ·) ⊆ modes C s := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩,hp⟩
  calc
    _ ≤ ∑ j ∈ s, if 0 < C (i-j) then C (i-j) else 0 := by
      apply sum_le_sum
      intro j _
      split
      · exact le_rfl
      · exact le_of_not_gt (by assumption)
    _ = ∑ j ∈ T, C (i-j) := (sum_filter ..).symm
    _ ≤ ∑ k ∈ modes C s, C k := by
      exact sum_le_sum_of_injOn (i - ·) sub_right_injective.injOn sub
        (fun _ _ => le_rfl) (fun _ hk _ => (mem_filter.mp hk).2.le)
    _ ≤ _ := by
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul (modes C s) C (C 0) (fun k _ => hC k)

/-- Let C be the real Fourier coefficients of μ'/h'(0), specified by the
successive limits in (15.24) and Proposition 15.6. Any nonempty frequency
set of diameter at most 2^(370n)/32 forces this many distinct positive modes
in its difference set. For an interval the exponent is 1 − 120/370 = 25/37. -/
theorem lowerMeasure_modes (A : ℕ → ℤ → ℝ) (C : ℤ → ℝ)
    (hA : ∀ L k, Tendsto (fun M => coeff exponent L M k) atTop (𝓝 (A L k)))
    (hC : ∀ k, Tendsto (fun L => A L k) atTop (𝓝 (C k)))
    (n : ℕ) (hn : 1 ≤ n) (s : Finset ℤ) (hs : Narrow n s) (hne : s.Nonempty) :
    (s.card:ℝ) / 2 * ((1/3 : ℝ)^1060 * ((1/2 : ℝ)^120)^n) ≤
      (modes C s).card * C 0 := by
  have hub (k : ℤ) : C k ≤ C 0 := by
    apply le_of_tendsto_of_tendsto (hC k) (hC 0)
    refine Eventually.of_forall fun L => ?_
    exact le_of_tendsto_of_tendsto (hA L k) (hA L 0)
      (Eventually.of_forall fun M => coeff_le_zero_mode exponent L M k)
  have hc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hne
  apply (mul_le_mul_iff_right₀ hc).mp
  refine le_trans ?_ (modes_upper C hub s)
  rw [← mul_assoc, ← mul_div_assoc, ← sq]
  apply ge_of_tendsto (tendsto_finsetSum (s ×ˢ s)
    (f := fun z L => A L (z.1-z.2)) (fun z _ => hC (z.1-z.2)))
  filter_upwards [eventually_ge_atTop (1060+1000*n)] with L hL
  apply ge_of_tendsto (tendsto_finsetSum (s ×ˢ s)
    (f := fun z M => coeff exponent L M (z.1-z.2)) (fun z _ => hA L (z.1-z.2)))
  exact Eventually.of_forall fun M => coeff_lower hn hL exponent_le hs M

end Green87
