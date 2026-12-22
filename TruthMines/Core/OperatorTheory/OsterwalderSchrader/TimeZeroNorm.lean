module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The physical norm of a bounded time-zero insertion

A reflected pairing is not an integral against a pointwise nonnegative density.
The extra observable sqrt(C² − |f|²) supplies the missing positive square. The
bound therefore also holds when C bounds f only almost everywhere.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation

open MeasureTheory
open scoped ComplexConjugate

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {μ : Measure X} [IsFiniteMeasure μ] {θ : C(X,X)}
  {A : StarSubalgebra ℂ C(X,ℂ)} {V : Submodule ℂ C(X,ℂ)} {q : V →ₗ[ℂ] H}

private def complement (C : ℝ) : C(ℂ,ℂ) :=
  ⟨fun z => (Real.sqrt (C^2-‖z‖^2) : ℂ), by fun_prop⟩

private theorem complement_identity (C : ℝ) (hC : 0 ≤ C) (z : ℂ) (hz : ‖z‖ ≤ C) :
    star z * z + star (complement C z) * complement C z = (C:ℂ)^2 := by
  have hn : 0 ≤ C^2-‖z‖^2 := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg z) hC).mpr hz)
  have h := congrArg Complex.ofReal (Real.sq_sqrt hn)
  push_cast at h
  change conj z * z + conj ((Real.sqrt (C^2-‖z‖^2):ℝ):ℂ) *
    ((Real.sqrt (C^2-‖z‖^2):ℝ):ℂ) = _
  rw [Complex.conj_mul',Complex.conj_ofReal]
  linear_combination h

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
private theorem reflected_energy (D : IsSliceDatum μ θ A V q) (f : A) (v : V) :
    inner ℂ (q (D.raw f v)) (q (D.raw f v)) =
      ∫ x, (star (f.val x)*f.val x) * (star (v.val (θ x))*v.val x) ∂μ := by
  rw [D.gram]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change star (f.val (θ x)*v.val (θ x))*(f.val x*v.val x) = _
  rw [D.fixes f x,star_mul]
  ring

/-- Null test vectors remain null after multiplication, and the same operator
bound holds on their completion. This proves the inequality in the reflected
norm rather than appealing only to ordinary ambient L² multiplication. -/
theorem raw_norm_le (D : IsSliceDatum μ θ A V q) (f : A) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f.val x‖ ≤ C) (v : V) :
    ‖q (D.raw f v)‖ ≤ C * ‖q v‖ := by
  let s : A := ⟨(complement C).comp f.val,D.functional f (complement C)⟩
  let W := fun x => star (v.val (θ x))*v.val x
  have hi (a : A) : Integrable (fun x => (star (a.val x)*a.val x)*W x) μ :=
    (show Continuous (fun x => (star (a.val x)*a.val x)*W x) by dsimp [W]; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eqInt : inner ℂ (q (D.raw f v)) (q (D.raw f v)) +
      inner ℂ (q (D.raw s v)) (q (D.raw s v)) = (C:ℂ)^2 * inner ℂ (q v) (q v) := by
    calc
      _ = ∫ x, ((star (f.val x)*f.val x)*W x + (star (s.val x)*s.val x)*W x) ∂μ := by
        rw [reflected_energy D f v,reflected_energy D s v,integral_add (hi f) (hi s)]
      _ = ∫ x, (C:ℂ)^2 * W x ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        rw [← add_mul]
        exact congrArg (· * W x) (complement_identity C hC (f.val x) hx)
      _ = _ := by rw [integral_const_mul,D.gram]
  have re_self (x : H) : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
  have hr := congrArg Complex.re eqInt
  simp only [Complex.add_re,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,re_self] at hr
  have hs : ‖q (D.raw f v)‖^2 ≤ (C*‖q v‖)^2 := by nlinarith [sq_nonneg ‖q (D.raw s v)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hs

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation
