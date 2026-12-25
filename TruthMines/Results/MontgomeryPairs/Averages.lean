module

public import TruthMines.Results.MontgomeryPairs.Sums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long averages of Montgomery's pair correlation function

This deduction takes the explicit formula, a continuous mean square
and the discrete moments as hypotheses. It concerns ordinates with
multiplicity, and counts every pair of different indices.
-/

@[expose] public section

open Real Filter Finset

namespace TruthMines.Results.MontgomeryPairs

variable {z : Spectrum} {T δ : ℝ}

private structure Bounds (z : Spectrum) (T δ : ℝ) : Prop where
  large : 1 < T
  radius : 0 < δ
  upper : z.closePairs T δ + z.n T ≤ 1.29296 * mainTerm T
  lower : 0.9361 * mainTerm T ≤ z.n T - 0.218*z.closePairs T δ
  tail : (∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), far δ (z.freq T i j)) ≤
    (6/δ^2) * mainTerm T

private theorem estimates (h : WindowInput z) : ∃ δ, ∀ᶠ T in atTop, Bounds z T δ := by
  obtain ⟨δ,hd,hδ⟩ := close_pairs h
  refine ⟨δ,?_⟩
  filter_upwards [hδ,eventually_gt_atTop (1:ℝ),
    z.asymptotic.eventually_const_le (show (0.99999:ℝ) < 1 by norm_num),
    z.asymptotic.eventually_le_const (show (1:ℝ) < 1.00001 by norm_num)] with T hc ht hl hu
  have hp := mainTerm_pos ht
  rw [le_div_iff₀ hp] at hl
  rw [div_le_iff₀ hp] at hu
  refine ⟨ht,hd,by linarith, by linarith,?_⟩
  apply (z.far_le T hd).trans
  apply (mul_le_mul_of_nonneg_right
    (show z.closePairs T δ + z.n T ≤ 1.5 * mainTerm T by linarith) (by positivity)).trans_eq
  ring

private theorem Bounds.increment (h : Bounds z T δ) (b : ℝ) {L : ℝ} (hl : 0 ≤ L) :
    z.primitiveSum T (b+L) - z.primitiveSum T b ≤
      (1.29296*(L+2)+12/δ^2) * mainTerm T := by
  apply (z.upper_sum h.large h.radius b hl).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right h.upper (by positivity : 0 ≤ L+2))
    (mul_le_mul_of_nonneg_right h.tail (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  ring

private theorem Bounds.from_zero (h : Bounds z T δ) {L : ℝ} (hl : 1 ≤ L) :
    (0.9361*(L-1) - 6/δ^2) * mainTerm T ≤ z.primitiveSum T L := by
  apply le_trans _ (z.lower_sum h.large h.radius hl)
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_right h.lower (sub_nonneg.mpr hl)) h.tail)
  exact le_of_eq (by ring)

/-- Long averages for every ordered spectrum satisfying the analytic
window inputs. The upper estimate is uniform over all real shifts. In
the lower estimate the length threshold may depend on the shift. -/
theorem long_averages_proof (h : WindowInput z) :
    (∀ᶠ L in atTop, ∀ᶠ T in atTop, ∀ b, z.average T b L < 1.293) ∧
    (∀ b ≥ 0, ∀ᶠ L in atTop, ∀ᶠ T in atTop, 0.936 < z.average T b L) := by
  obtain ⟨δ,hδ⟩ := estimates h
  constructor
  · filter_upwards [eventually_gt_atTop (0:ℝ),
      eventually_gt_atTop (25000*(2*1.29296+12/δ^2))] with L hl hL
    filter_upwards [hδ] with T ht
    intro b
    have hm := mainTerm_pos ht.large
    rw [Spectrum.average,Spectrum.integral_statistic, div_lt_iff₀ hl, div_lt_iff₀ hm]
    exact (ht.increment b hl.le).trans_lt (mul_lt_mul_of_pos_right (by linarith) hm)
  · intro b hb
    filter_upwards [eventually_ge_atTop (1:ℝ),
      eventually_gt_atTop (10000*(0.9361+1.29296*(b+2)+18/δ^2))] with L hl hL
    filter_upwards [hδ] with T ht
    have hm := mainTerm_pos ht.large
    have h₁ := ht.increment 0 hb
    rw [zero_add,z.primitive_zero,sub_zero] at h₁
    have h₂ := (ht.from_zero hl).trans (z.primitive_mono ht.large (le_add_of_nonneg_left hb))
    rw [Spectrum.average,Spectrum.integral_statistic, lt_div_iff₀ (by linarith : 0 < L), lt_div_iff₀ hm]
    apply lt_of_lt_of_le _ (sub_le_sub h₂ h₁)
    rw [← sub_mul]
    apply mul_lt_mul_of_pos_right _ hm
    rw [show 18/δ^2 = 6/δ^2 + 12/δ^2 by ring] at hL
    linarith

end TruthMines.Results.MontgomeryPairs
