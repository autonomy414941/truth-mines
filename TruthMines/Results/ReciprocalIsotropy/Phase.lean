module

public import TruthMines.Results.CirclePolarization.Transport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Regression for a common phase

Given a pair of rows, rotate them through an angle θ. Each resulting
coordinate ratio has the same mean conditional on their weighted sum.
This identity is used both unweighted and multiplied by a rotation-invariant
inverse determinant.
-/

@[expose] public section

open MeasureTheory Set Real Finset
open TruthMines.CirclePolarization

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma cyclic_order {a : ι → ℝ} (hinj : Function.Injective a)
    (hspan : ∀ i j, a i < a j + π) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Cyclic (a ∘ e) := by
  let : LinearOrder ι := LinearOrder.lift' a hinj
  let e := (univ : Finset ι).orderIsoOfFin (card_univ (α := ι))
  let p := e.toEquiv.trans <| Equiv.subtypeUnivEquiv (fun _ => mem_univ _)
  exact ⟨p, (fun _ _ h => e.strictMono h), fun i => hspan _ _⟩

private lemma cot_period (a x : ℝ) : cot (x + π - a) = cot (x - a) := by
  rw [add_sub_right_comm, cot_eq_cos_div_sin, cos_add_pi, sin_add_pi, neg_div_neg_eq,
    cot_eq_cos_div_sin]

private lemma common_period {κ : Type*} [Fintype κ] (w a : κ → ℝ) (x : ℝ) :
    phase w a (x + π) = phase w a x := by simp [phase, cot_period]

private lemma cyclic_cancel {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (ha : Cyclic a) (g : ℝ → ℝ) {p : ℝ → ℝ}
    (hp : Function.Periodic p π)
    (hz : ∀ t, (∑ k, branch w a p k t) = 0) :
    (∫ θ in 0..π, p θ * g (-phase w a θ)) = 0 := by
  let f := fun θ => p θ * g (-phase w a θ)
  have hper : Function.Periodic f π := fun θ => by simp [f, hp θ, common_period]
  change (∫ θ in 0..π, f θ) = 0
  rw [show (∫ θ in 0..π, f θ) = ∫ θ in a 0..a 0 + π, f θ from
    by simpa using hper.intervalIntegral_add_eq 0 (a 0)]
  by_cases hf : IntervalIntegrable f volume (a 0) (a 0 + π)
  · rw [(ha.transport hw hf).2]
    have h (t : ℝ) : (∑ k, branch w a f k t) = 0 := by
      rw [← zero_mul (g (-t)), ← hz t, sum_mul]
      exact sum_congr rfl fun k _ => by
        simp only [branch, f, (ha.fiber hw t).level]
        ring
    simp_rw [h, integral_zero]
  · exact intervalIntegral.integral_undef hf

private lemma branch_cancel {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (ha : Cyclic a) (i j : Fin n) (t : ℝ) :
    (∑ k, branch w a (fun x => cot (x - a i) - cot (x - a j)) k t) = 0 := by
  have h₀ := (ha.fiber hw t).cotangent hw i
  have h₁ := (ha.fiber hw t).cotangent hw j
  rw [← sub_eq_zero.mpr (h₀.trans h₁.symm), ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by simp only [branch]; ring

private lemma branch_double {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (ha : Cyclic a) {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    (∑ k, branch w a (fun x => 1 + cot (x - a i) * cot (x - a j)) k t) = 0 := by
  rw [← mul_zero (cot (a i - a j)), ← branch_cancel hw ha i j t, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hk := (ha.fiber hw t).regular k
  have he : root w a k t - a j - (root w a k t - a i) = a i - a j := by ring
  have H := cot_product (hk i) (hk j) (by rw [he]; exact ha.separated i j h)
  rw [he] at H
  simp only [branch, H, mul_div_assoc]

private lemma cyclic_double {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (ha : Cyclic a) {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (g : ℝ → ℝ) :
    (∫ θ in 0..π, (cot (θ - a i) - cot (θ - a j)) * (cot (θ - a k) - cot (θ - a l)) *
      g (-phase w a θ)) = 0 := by
  refine cyclic_cancel hw ha g (p := fun θ =>
    (cot (θ - a i) - cot (θ - a j)) * (cot (θ - a k) - cot (θ - a l)))
    (fun θ => by simp only [cot_period]) fun t => ?_
  have H := congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (branch_double hw ha hik t) (branch_double hw ha hil t))
    (congrArg₂ (· - ·) (branch_double hw ha hjk t) (branch_double hw ha hjl t))
  simp only [sub_zero, ← sum_sub_distrib] at H
  refine Eq.trans (sum_congr rfl fun m _ => ?_) H
  simp only [branch]
  ring

private lemma cyclic_law {n : ℕ} [NeZero n] {a w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hm : mass w = 1) (ha : Cyclic a)
    {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    (∫ θ in 0..π, g (-phase w a θ)) = ∫ t, g (-t) / (1 + t ^ 2) := by
  let f := fun θ => g (-phase w a θ)
  have hp : Function.Periodic f π := fun θ => by simp [f, common_period]
  have hf : IntervalIntegrable f volume (a 0) (a 0 + π) := by
    refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top ?_
      K (ae_of_all _ fun θ => hb _))
    apply Measurable.aestronglyMeasurable
    unfold f phase
    simp only [cot_eq_cos_div_sin]
    fun_prop
  change (∫ θ in 0..π, f θ) = _
  rw [show (∫ θ in 0..π, f θ) = ∫ θ in a 0..a 0 + π, f θ from
    by simpa using hp.intervalIntegral_add_eq 0 (a 0), (ha.transport hw hf).2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have H := (ha.fiber hw t).density hw
  rw [hm, one_pow] at H
  simp only [branch, f, (ha.fiber hw t).level, ← mul_one_div (g (-t)), ← mul_sum, H]

/-- The polar angle of a column, shifted to the zero of its rotated first coordinate. -/
def pole (r : ℝ) := arctan r - π / 2

lemma rotated_ratio (x y θ : ℝ) (hx : x ≠ 0) :
    (-sin θ * x + cos θ * y) / (cos θ * x + sin θ * y) =
      cot (θ - pole (y / x)) := by
  let α := arctan (y / x)
  have hα : cos α ≠ 0 := (cos_arctan_pos _).ne'
  have hy : sin α * x = y * cos α := by
    exact (div_eq_div_iff hα hx).mp (by rw [← tan_eq_sin_div_cos]; exact tan_arctan _)
  rw [cot_eq_cos_div_sin, show θ - pole (y / x) = θ - α + π / 2 from by unfold pole α; ring,
    cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, sin_sub]
  conv_rhs => rw [← mul_div_mul_right _ _ hx]
  conv_lhs => rw [← mul_div_mul_right _ _ hα]
  congr 1
  · linear_combination -cos θ * hy
  · linear_combination -sin θ * hy

def tilt (w r : ι → ℝ) (θ : ℝ) := ∑ i, w i * cot (θ - pole (r i))

private lemma order_poles {r : ι → ℝ} (hr : Function.Injective r) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Cyclic (pole ∘ r ∘ e) :=
  cyclic_order (a := pole ∘ r)
    (fun _ _ h => hr (arctan_injective (sub_left_inj.mp h)))
    fun i j => by
      simp only [Function.comp_apply, pole]
      linarith [arctan_lt_pi_div_two (r i), neg_pi_div_two_lt_arctan (r j)]

omit [Nonempty ι] in
private lemma tilt_eq (w r : ι → ℝ) (e : Fin (Fintype.card ι) ≃ ι) (θ : ℝ) :
    tilt w r θ = -phase (w ∘ e) (pole ∘ r ∘ e) θ := by
  unfold tilt phase
  rw [neg_neg]
  exact (e.sum_comp (fun j => w j * cot (θ - pole (r j)))).symm

theorem angle_regression {w r : ι → ℝ} (hw : ∀ i, 0 < w i) (hr : Function.Injective r)
    (i j : ι) (g : ℝ → ℝ) :
    (∫ θ in 0..π, (cot (θ - pole (r i)) - cot (θ - pole (r j))) * g (tilt w r θ)) = 0 := by
  obtain ⟨e, he⟩ := order_poles hr
  simp_rw [tilt_eq w r e]
  refine cyclic_cancel (w := w ∘ e) (fun k => hw _) he g (p := fun θ =>
    cot (θ - pole (r i)) - cot (θ - pole (r j))) (fun θ => by simp only [cot_period]) ?_
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    branch_cancel (w := w ∘ e) (fun k => hw _) he (e.symm i) (e.symm j)

theorem angle_double {w r : ι → ℝ} (hw : ∀ i, 0 < w i) (hr : Function.Injective r)
    {i j k l : ι} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (g : ℝ → ℝ) :
    (∫ θ in 0..π, (cot (θ - pole (r i)) - cot (θ - pole (r j))) *
      (cot (θ - pole (r k)) - cot (θ - pole (r l))) * g (tilt w r θ)) = 0 := by
  obtain ⟨e, he⟩ := order_poles hr
  simp_rw [tilt_eq w r e]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    cyclic_double (w := w ∘ e) (fun k => hw _) he (e.symm.injective.ne hik)
      (e.symm.injective.ne hil) (e.symm.injective.ne hjk) (e.symm.injective.ne hjl) g

theorem angle_law {w r : ι → ℝ} (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 1)
    (hr : Function.Injective r) {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    (∫ θ in 0..π, g (tilt w r θ)) = ∫ t, g (-t) / (1 + t ^ 2) := by
  obtain ⟨e, he⟩ := order_poles hr
  simp_rw [tilt_eq w r e]
  exact cyclic_law (w := w ∘ e) (fun k => hw _) ((e.sum_comp w).trans hm) he hg hb

end TruthMines.ReciprocalIsotropy
