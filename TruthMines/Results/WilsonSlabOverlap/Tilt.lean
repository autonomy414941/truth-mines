module

public import TruthMines.Results.WilsonSlabOverlap.Twist
public import TruthMines.Results.WilsonSlabOverlap.Turn

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient
open scoped Quaternion RealInnerProductSpace
variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

theorem edge_tilt (U : Field n) (e : Edge n) (y : ℍ) (g : G)
    (hi : (quat g).im = y.im) (hr : 1 - (quat g).re ≤ ‖y‖ ^ 2) :
    ⟪y,score U e⟫ - 6 * ‖y‖ ^ 2 ≤ ∑ q ∈ incidentSlots e,
      ((quat (cycle U q * g⁻¹)).re - (quat (cycle U q)).re) := by
  have h : ((incidentSlots e).card : ℝ) ≤ 6 := by exact_mod_cast incidentSlots_card_le_six e
  refine le_trans ?_ (Finset.sum_le_sum (s:=incidentSlots e) fun q _ =>
    tilt_one y g (cycle U q) hi hr)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, score, inner_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (sq_nonneg _)) _

omit [NeZero n] in
theorem extended_field {e : ι → Edge n} (he : Function.Injective e) (g : ι → G) :
    ∃ f : Field n, Supported f (Finset.univ.image e) ∧ ∀ i, f (e i) = g i := by
  classical
  refine ⟨Function.extend e g 1, ?_, he.extend_apply _ _⟩
  intro k hk
  rw [Function.extend_apply' _ _ _ (by simpa using hk)]
  rfl

/-- A change of variables with energy cost independent of the number of links. -/
theorem vector_tilt {e : ι → Edge n} (he : Function.Injective e)
    (hs : Sparse (Finset.univ.image e)) (v : ι → ℍ) (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ f : Field n, Supported f (Finset.univ.image e) ∧ ∀ U : Field n,
      Real.exp (t * ∑ i, ⟪v i,score U (e i)⟫ - 6) * boltzmannWeight (t^2) U ≤
        boltzmannWeight (t^2) (f * U) := by
  have ht0 : 0 < t := by linarith
  let y (i : ι) := t⁻¹ • v i
  have hy (i : ι) : ‖y i‖ ≤ 1 := by
    rw [show y i = t⁻¹ • v i from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le,
      inv_mul_le_iff₀ ht0, mul_one]
    have hi := (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)).trans hv
    nlinarith
  choose g hi hpos hr using fun i => small_turn (y i) (hy i)
  obtain ⟨f,hf,heq⟩ := extended_field he g
  refine ⟨f,hf,fun U => ?_⟩
  rw [boltzmannWeight, boltzmannWeight, ← Real.exp_add, Real.exp_le_exp, ← le_sub_iff_add_le]
  rw [sub_neg_eq_add, action_twist hs hf, Finset.sum_image he.injOn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => edge_tilt U (e i) (y i) (f (e i))
      (heq i ▸ hi i) (heq i ▸ hr i))) (sq_nonneg _))
  simp only [y, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le,
    mul_pow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  linarith

end TruthMines.Results.WilsonSlabOverlap
