module

public import TruthMines.EFunctions.Projection
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Strict E-functions with algebraic coefficients

Choose a number field of definition. The size condition runs over
every complex embedding, and one integer clears all Taylor derivatives
through each cutoff. The integral basis gives the denominators of the
rational coordinates. Its trace dual gives their Archimedean bounds.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries NumberField
open scoped Nat NumberField
open ExponentialSubspace (integers)

variable {K : Type} [Field K] [NumberField K]

def jets (n : ℕ) (f : PowerSeries K) : K := (n ! : K) * coeff n f

/-- The arithmetic conditions for strict E-functions over a number field. -/
def EArithmetic (f : PowerSeries K) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ (∀ n : ℕ, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (jets n f)‖ ≤ H^(n+1)) ∧
    ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ H^(n+1) ∧
      ∀ i ≤ n, IsIntegral ℤ ((d : K) * jets i f)

/-- A strict E-function over a number field, with arbitrary singularities. -/
def IsStrict (f : PowerSeries K) : Prop := EArithmetic f ∧ DFinite f

abbrev BasisIndex (K : Type) [Field K] [NumberField K] :=
  Free.ChooseBasisIndex ℤ (𝓞 K)

variable {f : PowerSeries K}

lemma jet_project (L : Dual ℚ K) (f : PowerSeries K) (n : ℕ) :
    jet n (project L f) = L (jets n f) := by
  rw [jet_apply,coeff_project,jets]
  simpa only [nsmul_eq_mul] using (map_nsmul L (n !) (coeff n f)).symm

lemma coord_integral (i : BasisIndex K) {x : K} (h : IsIntegral ℤ x) :
    (integralBasis K).coord i x ∈ integers := by
  let z : 𝓞 K := ⟨x,h⟩
  exact ⟨(RingOfIntegers.basis K).repr z i, (integralBasis_repr_apply K z i).symm⟩

lemma coord_bound (i : BasisIndex K) (x : K) {B : ℝ}
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) :
    ‖(integralBasis K).coord i x‖ ≤
      (∑ σ : K →ₐ[ℚ] ℂ, ‖σ ((integralBasis K).traceDual i)‖) * B := by
  classical
  let b := integralBasis K
  have he : b.coord i x = Algebra.trace ℚ K (x * b.traceDual i) := by
    rw [Basis.coord_apply, ← b.traceDual_traceDual, Basis.traceDual_repr_apply,
      Algebra.traceForm_apply,b.traceDual_traceDual]
  rw [he,← rat_norm]
  change ‖algebraMap ℚ ℂ _‖ ≤ _
  rw [trace_eq_sum_embeddings ℂ, sum_mul]
  apply norm_sum_le_of_le
  intro σ _
  rw [map_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h σ) (norm_nonneg _)

theorem EArithmetic.coord (h : EArithmetic f) (i : BasisIndex K) :
    Arithmetic (project ((integralBasis K).coord i) f) := by
  obtain ⟨H,hH,ha,hd⟩ := h
  let A := max 1 (∑ σ : K →ₐ[ℚ] ℂ, ‖σ ((integralBasis K).traceDual i)‖)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A*H,one_le_mul_of_one_le_of_one_le hA hH,fun n => ?_,fun n => ?_⟩
  · rw [jet_project,mul_pow]
    exact (coord_bound i _ (ha n)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ hA (by omega))) (by positivity))
  · obtain ⟨d,hpos,hb,hi⟩ := hd n
    refine ⟨d,hpos,hb.trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) hA) _), fun j hj => ?_⟩
    rw [jet_project]
    have h' := coord_integral i (hi j hj)
    simpa only [← nsmul_eq_mul,map_nsmul] using h'

theorem IsStrict.coord (h : IsStrict f) (i : BasisIndex K) :
    IsEFunction (project ((integralBasis K).coord i) f) :=
  ⟨h.1.coord i,h.2.project_holonomic _⟩

end TruthMines.EFunctions
