module

public import TruthMines.Results.SpherePackingArc.Edge
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Extending the cancellation estimate

A single finite rectangle suffices. The right side can be taken farther
out than the cardinality of the configuration, since the unscaled pair
sum is bounded by the number of ordered pairs.
-/

public section
noncomputable section
open Complex Set Metric
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private def damped (X : ι → E) (m : ℕ) (w : ℂ) : ℂ :=
  (w⁻¹ ^ m * theta X (argument w)) *
    Complex.exp (-(m : ℂ) * (I * Complex.exp (4 * (12 - w))))

private lemma damped_diff (X : ι → E) (m : ℕ) {w : ℂ} (hx : 12 ≤ w.re) :
    DifferentiableAt ℂ (damped X m) w := by
  have hne : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hx
    norm_num at hx
  have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_id.inv hne
  have harg : DifferentiableAt ℂ argument w := hinv.const_add _
  unfold damped theta
  refine DifferentiableAt.mul ((hinv.pow _).mul ?_) ?_
  · refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
    exact ((harg.const_mul _).mul_const _).cexp
  · exact (((((differentiableAt_const (12 : ℂ)).sub differentiableAt_id).const_mul
      (4 : ℂ)).cexp.const_mul I).const_mul (-(m : ℂ))).cexp

private lemma damped_bound (X : ι → E) (m : ℕ) (w : ℂ) (B : ℝ) :
    ‖damped X m w‖ ≤ B ↔
      ‖w‖⁻¹ ^ m * ‖theta X (argument w)‖ ≤ B * Real.exp (m * cost w) := by
  have he : (-(m : ℂ) * (I * Complex.exp (4 * (12 - w)))).re = -(m * cost w) := by
    simp [cost, Complex.exp_im, Complex.neg_re,
      Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.sub_re]
  rw [damped, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp, he, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]

private lemma right_bound (X : ι → E) {m : ℕ} (hm : m ≠ 0)
    {w : ℂ} (hx : 12 ≤ w.re) (hn : (Fintype.card ι : ℝ) ≤ w.re) :
    ‖w‖⁻¹ ^ m * ‖theta X (argument w)‖ ≤ 2 * control X m * Fintype.card ι := by
  have hw : 1 ≤ ‖w‖ := by linarith [w.re_le_norm]
  have hu : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hq := (hn.trans w.re_le_norm).trans (le_self_pow₀ hw hm)
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hu _), ← mul_assoc]
  refine (theta_card X _ (argument_pos hx).le).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ hcard
  exact hq.trans (le_mul_of_one_le_right (pow_pos hu _).le (by linarith [one_le_control X m]))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma on_edge (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    (hm : m ≠ 0) {w : ℂ} (hx : 12 ≤ w.re) (hy : 0 ≤ w.im) (hy' : w.im ≤ 1/2)
    (h : w.im = 0 ∨ w.im = 1/2 ∨ w.re = 12 ∨ (Fintype.card ι : ℝ) ≤ w.re) :
    ‖damped X m w‖ ≤ 2 * control X m * Fintype.card ι := by
  rw [damped_bound]
  have hM := control_pos X m
  have he : 1 ≤ Real.exp (m * cost w) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg hy hy'))
  rcases h with h|h|h|h
  · exact bottom_or_left X m hx hy hy' (Or.inl h)
  · exact (top X hd hx h).trans (le_mul_of_one_le_right (by positivity) he)
  · exact bottom_or_left X m hx hy hy' (Or.inr h)
  · exact (right_bound X hm hx h).trans (le_mul_of_one_le_right (by positivity) he)

/-- The cost of the left edge decays exponentially along the half-strip. -/
lemma strip_estimate (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    (hm : m ≠ 0) {w : ℂ} (hx : 12 ≤ w.re) (hy : 0 ≤ w.im) (hy' : w.im ≤ 1/2) :
    ‖w‖⁻¹ ^ m * ‖theta X (argument w)‖ ≤
      2 * control X m * Fintype.card ι * Real.exp (m * cost w) := by
  let R := max (Fintype.card ι : ℝ) w.re + 1
  have hR : w.re < R := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hN : (Fintype.card ι : ℝ) ≤ R :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ := hx.trans_lt hR
  have h₂ : (0:ℝ) < 1/2 := by norm_num
  let U := Ioo (12:ℝ) R ×ℂ Ioo 0 (1/2)
  have hu : closure U = Icc (12:ℝ) R ×ℂ Icc 0 (1/2) := by
    unfold U
    rw [closure_reProdIm, closure_Ioo h₁.ne, closure_Ioo h₂.ne]
  have hf : DiffContOnCl ℂ (damped X m) U := by
    apply DifferentiableOn.diffContOnCl
    rw [hu]
    exact fun z hz => (damped_diff X m hz.1.1).differentiableWithinAt
  rw [← damped_bound]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hf (fun z hz => ?_) ?_
  · have hz' := frontier_subset_closure hz
    change z ∈ closure U at hz'
    rw [hu] at hz'
    refine on_edge X hd hm hz'.1.1 hz'.2.1 hz'.2.2 ?_
    change z ∈ frontier (Ioo (12:ℝ) R ×ℂ Ioo 0 (1/2)) at hz
    rw [frontier_reProdIm, frontier_Ioo h₁, frontier_Ioo h₂] at hz
    rcases hz with ⟨_, h|h⟩ | ⟨h|h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (hN.trans_eq (show z.re = R from h).symm)))
  · change w ∈ closure U
    rw [hu]
    exact ⟨⟨hx,hR.le⟩,hy,hy'⟩

end SpherePackingArc
