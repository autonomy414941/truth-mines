module

public import TruthMines.Results.SpinTransport.Hilbert
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Real time and Hilbert norm

For the skew-adjoint generator `G=iH`, use the exact Heisenberg evolution. The
only time estimate needed on the microscopic dynamics is a mean value bound.
-/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Frobenius
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def rate (G A : Op ι) := G*A - A*G
def step (G : Op ι) (t : ℝ) (A : Op ι) := flow G t A - A

omit [Nonempty ι] in
theorem rate_add (G A B : Op ι) : rate G (A+B) = rate G A + rate G B := by
  unfold rate
  simp only [mul_add, add_mul]
  abel

omit [Nonempty ι] in
theorem rate_smul (G : Op ι) (c : ℝ) (A : Op ι) : rate G (c • A) = c • rate G A := by
  simp [rate, smul_sub]

omit [DecidableEq ι] [Nonempty ι] in
theorem rate_sum {α : Type*} (G : Op ι) (s : Finset α) (f : α → Op ι) :
    rate G (∑ i ∈ s, f i) = ∑ i ∈ s, rate G (f i) := by
  simp [rate, sum_mul, mul_sum, sum_sub_distrib]

omit [DecidableEq ι] [Nonempty ι] in
theorem rate_mul (G A B : Op ι) : rate G (A*B) = rate G A * B + A * rate G B := by
  simp [rate, Matrix.mul_assoc, mul_sub, sub_mul]

omit [DecidableEq ι] [Nonempty ι] in
theorem rate_sum_left {α : Type*} (s : Finset α) (f : α → Op ι) (A : Op ι) :
    rate (∑ i ∈ s, f i) A = ∑ i ∈ s, rate (f i) A := by
  simp [rate, sum_mul, mul_sum, sum_sub_distrib]

omit [Nonempty ι] in
@[simp] theorem flow_zero (G A : Op ι) : flow G 0 A = A := by simp [flow]

omit [Nonempty ι] in
theorem flow_sum {α : Type*} (G : Op ι) (t : ℝ) (s : Finset α) (f : α → Op ι) :
    flow G t (∑ i ∈ s, f i) = ∑ i ∈ s, flow G t (f i) := by
  simp [flow, sum_mul, mul_sum]

omit [Nonempty ι] in
theorem flow_smul (G : Op ι) (t c : ℝ) (A : Op ι) :
    flow G t (c • A) = c • flow G t A := by
  simp [flow]

omit [Nonempty ι] in
theorem flow_sub (G : Op ι) (t : ℝ) (A B : Op ι) :
    flow G t (A-B) = flow G t A - flow G t B := by simp [flow, mul_sub, sub_mul]

omit [Nonempty ι] in
theorem exp_cancel (G : Op ι) (t : ℝ) : exp (t • G) * exp (t • -G) = 1 := by
  rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • G) |>.neg_right)]
  simp

omit [Nonempty ι] in
theorem flow_mul (G : Op ι) (t : ℝ) (A B : Op ι) :
    flow G t (A*B) = flow G t A * flow G t B := by
  have he := exp_cancel (-G) t
  rw [neg_neg] at he
  unfold flow
  symm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (exp (t • -G)), he,
    Matrix.mul_one]
  simp [Matrix.mul_assoc]

omit [Nonempty ι] in
theorem flow_twice (G : Op ι) (t : ℝ) (A : Op ι) :
    flow G (2*t) A = flow G t (flow G t A) := by
  unfold flow
  simp only [two_mul, add_smul, Matrix.exp_add_of_commute (t • G) (t • G) (Commute.refl _),
    Matrix.exp_add_of_commute (t • -G) (t • -G) (Commute.refl _),
    Matrix.mul_assoc]

omit [Nonempty ι] in
theorem flow_adj {G : Op ι} (hG : Gᴴ = -G) (t : ℝ) (A : Op ι) :
    (flow G t A)ᴴ = flow G t Aᴴ := by
  simp [flow, conjTranspose_mul, ← Matrix.exp_conjTranspose, hG, Matrix.mul_assoc]

omit [Nonempty ι] in
theorem pair_flow {G : Op ι} (hG : Gᴴ = -G) (t : ℝ) (A B : Op ι) :
    pair (flow G t A) (flow G t B) = pair A B := by
  have he := exp_cancel (-G) t
  rw [neg_neg] at he
  unfold pair TruthMines.Core.LinearAlgebra.hsInner
  rw [flow_adj hG, ← flow_mul, flow, trace_mul_cycle, he, one_mul]

omit [Nonempty ι] in
theorem size_flow {G : Op ι} (hG : Gᴴ = -G) (t : ℝ) (A : Op ι) :
    size (flow G t A) = size A := by rw [size, pair_flow hG, size]

omit [Nonempty ι] in
theorem step_sum {α : Type*} (G : Op ι) (t : ℝ) (s : Finset α) (f : α → Op ι) :
    step G t (∑ i ∈ s, f i) = ∑ i ∈ s, step G t (f i) := by
  simp only [step, flow_sum, sum_sub_distrib]

omit [Nonempty ι] in
theorem step_smul (G : Op ι) (t c : ℝ) (A : Op ι) :
    step G t (c • A) = c • step G t A := by simp [step, flow_smul, smul_sub]

omit [Nonempty ι] in
theorem step_sub (G : Op ι) (t : ℝ) (A B : Op ι) :
    step G t (A-B) = step G t A - step G t B := by
  simp only [step, flow_sub]
  abel

omit [Nonempty ι] in
theorem step_mul (G : Op ι) (t : ℝ) (A B : Op ι) :
    step G t (A*B) = step G t A * flow G t B + A * step G t B := by
  simp [step, flow_mul, mul_sub, sub_mul]

omit [Nonempty ι] in
theorem step_twice (G : Op ι) (t : ℝ) (A : Op ι) :
    step G (2*t) A = step G t A + flow G t (step G t A) := by
  simp [step, flow_twice, flow_sub]

omit [Nonempty ι] in
theorem pair_deriv (G A B : Op ι) (t : ℝ) :
    HasDerivAt (fun s => pair (flow G s A) B) (pair (flow G t (rate G A)) B) t := by
  let l : Op ι →ₗ[ℝ] ℝ := {
    toFun := fun X => pair X B
    map_add' := fun X Y => pair_add_l X Y B
    map_smul' := fun r X => pair_smul_l r X B }
  let L : Op ι →L[ℝ] ℝ := ⟨l, l.continuous_of_finiteDimensional⟩
  have hd : HasDerivAt (fun s => flow G s A) (flow G t (rate G A)) t := by
    have hh := ((hasDerivAt_exp_smul_const G t).mul_const A).mul
      (hasDerivAt_exp_smul_const' (-G) t)
    convert hh using 1 <;> try rfl
    simp [flow, rate, Matrix.mul_assoc, mul_add, add_mul, sub_eq_add_neg]
    rfl
  exact L.hasFDerivAt.comp_hasDerivAt t hd

omit [Nonempty ι] in
theorem pair_step_mvt (G A B : Op ι) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Set.Ioo 0 t, pair (step G t A) B = t * pair (flow G s (rate G A)) B := by
  have hd := pair_deriv G A B
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  rw [flow_zero, sub_zero, ← pair_sub_l] at he
  exact ⟨s, hs, (eq_div_iff ht.ne').mp he |>.symm.trans (mul_comm _ _)⟩

theorem step_bound {G : Op ι} (hG : Gᴴ = -G) {t : ℝ} (ht : 0 < t) (A : Op ι) :
    size (step G t A) ≤ t * size (rate G A) := by
  rcases (size_nn (step G t A)).eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg ht.le (size_nn _)
  obtain ⟨s, _, hs⟩ := pair_step_mvt G A (step G t A) ht
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← pow_two, size_sq, hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  simpa only [size_flow hG] using (le_abs_self _).trans (pair_le (flow G s (rate G A))
    (step G t A))

end TruthMines.Results.SpinTransport
