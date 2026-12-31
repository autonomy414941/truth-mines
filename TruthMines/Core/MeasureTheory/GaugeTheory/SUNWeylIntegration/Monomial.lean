module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TorusFlow
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.FlowCalculus
public import Mathlib.Topology.Algebra.GroupWithZero

/-! # Laurent monomials on the determinant-one torus

The coordinate characters are taken on the actual compact diagonal
subgroup. Their values along centered angle motions give the needed Haar
orthogonality without using any spectral density theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory Classical
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

open TruthMines.Core.LinearAlgebra

variable {N : ℕ}

theorem coord_star (t : Torus N) (i : Fin N) : star (coord t i) = (coord t i)⁻¹ := by
  apply ((mul_eq_one_iff_inv_eq₀ (coord_ne_zero t i)).mp ?_).symm
  rw [complex_mul_star_eq_norm_sq, coord_norm]
  norm_num

/-- An actual Laurent monomial in the diagonal-coordinate characters. -/
def torusMonomial (m : Fin N → ℤ) : C(Torus N,ℂ) :=
  ⟨fun t => ∏ i, coord t i ^ m i, continuous_finsetProd _ fun i _ =>
    (continuous_coord i).zpow₀ _ fun t => Or.inl (coord_ne_zero t i)⟩

@[simp] theorem torusMonomial_apply (m : Fin N → ℤ) (t : Torus N) :
    torusMonomial m t = ∏ i, coord t i ^ m i := rfl

@[simp] theorem torusMonomial_zero : torusMonomial (0 : Fin N → ℤ) = 1 := by
  ext t
  simp

theorem torusMonomial_add (m n : Fin N → ℤ) :
    torusMonomial (m+n) = torusMonomial m * torusMonomial n := by
  ext t
  simp only [torusMonomial_apply, Pi.add_apply, ContinuousMap.mul_apply,
    zpow_add₀ (coord_ne_zero t _), Finset.prod_mul_distrib]

theorem star_torusMonomial (m : Fin N → ℤ) :
    star (torusMonomial m) = torusMonomial (-m) := by
  ext t
  change star (∏ i, coord t i ^ m i) = ∏ i, coord t i ^ (-m i)
  simp only [star_prod,star_zpow₀,coord_star,inv_zpow,zpow_neg]

theorem torusMonomial_mul (m : Fin N → ℤ) (t u : Torus N) :
    torusMonomial m (t*u) = torusMonomial m t * torusMonomial m u := by
  simp only [torusMonomial_apply,coord_mul,mul_zpow,Finset.prod_mul_distrib]

/-- The centered angle frequency of a Laurent character. -/
def frequency (m : Fin N → ℤ) (a : Fin N) : ℝ :=
  ∑ i, (m i : ℝ) * angleDirection a i

theorem frequency_of_sum_zero (m : Fin N → ℤ) (hm : ∑ i, m i = 0) (a : Fin N) :
    frequency m a = (m a : ℝ) := by
  simp only [frequency,angleDirection,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← Int.cast_sum,hm]
  simp

theorem torusMonomial_phase (hN : 0 < N) (m : Fin N → ℤ) (a : Fin N) (s : ℝ) :
    torusMonomial m (phaseMotion hN a s) =
      Complex.exp (((s * frequency m a : ℝ) : ℂ) * Complex.I) := by
  simp only [torusMonomial_apply,coord_phaseMotion, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 1
  calc
    _ = ∑ i, (((s * ((m i : ℝ) * angleDirection a i) : ℝ) : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, frequency]

/-- The actual derivative of a torus character along a centered motion. -/
theorem along_monomial (hN : 0 < N) (m : Fin N → ℤ) (a : Fin N) :
    Along (phaseMotion hN a) (torusMonomial m)
      ((Complex.I * (frequency m a : ℂ)) • torusMonomial m) := by
  intro t s
  simp only [torusMonomial_mul,torusMonomial_phase,ContinuousMap.smul_apply,smul_eq_mul]
  have h := (((hasDerivAt_id s).mul_const (frequency m a)).ofReal_comp.mul_const Complex.I).cexp
  have hh := h.const_mul (torusMonomial m t)
  simpa [id_eq,one_mul,mul_assoc,mul_comm,mul_left_comm] using hh

/-- A centered frequency is the coordinate exponent minus the mean exponent. -/
theorem frequency_eq_sub_mean (m : Fin N → ℤ) (a : Fin N) :
    frequency m a = (m a : ℝ) - (∑ i, (m i : ℝ))*(N:ℝ)⁻¹ := by
  simp only [frequency,angleDirection,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,← Finset.sum_mul]
  simp

/-- The full character orthogonality relation on the determinant-one
torus: precisely the constant exponent vectors give the trivial character. -/
theorem integral_monomial (hN : 0 < N) (m : Fin N → ℤ) :
    (∫ t, torusMonomial m t ∂torusHaar N) =
      if ∃ c : ℤ, ∀ i, m i = c then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨c,hc⟩ := h
    have hm (t : Torus N) : torusMonomial m t = 1 := by
      simp only [torusMonomial_apply,hc,Finset.prod_zpow,coord_prod,one_zpow]
    simp only [hm,integral_const,probReal_univ,one_smul]
  · have hf : ∃ a, frequency m a ≠ 0 := by
      by_contra! hz
      let i0 : Fin N := ⟨0,hN⟩
      apply h
      refine ⟨m i0,fun i => ?_⟩
      have h1 := hz i
      have h2 := hz i0
      rw [frequency_eq_sub_mean] at h1 h2
      exact_mod_cast (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
    obtain ⟨a,ha⟩ := hf
    let s := Real.pi / frequency m a
    let u := phaseMotion hN a s
    have hu : torusMonomial m u = -1 := by
      rw [torusMonomial_phase]
      change Complex.exp (((Real.pi / frequency m a * frequency m a : ℝ) : ℂ) * Complex.I) = _
      rw [div_mul_cancel₀ _ ha]
      exact Complex.exp_pi_mul_I
    have hh := integral_mul_left_eq_self (μ := torusHaar N) (fun t : Torus N => torusMonomial m t) u
    simp_rw [torusMonomial_mul,hu,neg_one_mul,integral_neg] at hh
    linear_combination -(1/2 : ℂ) * hh

/-- A nonzero character whose exponents sum to zero has zero actual
torus Haar mean. This is the zero-total-degree specialization of full
determinant-one character orthogonality. -/
theorem integral_monomial_zero_sum (hN : 0 < N) (m : Fin N → ℤ)
    (hm : ∑ i, m i = 0) (hne : m ≠ 0) :
    (∫ t, torusMonomial m t ∂torusHaar N) = 0 := by
  classical
  rw [integral_monomial hN]
  apply ite_eq_right
  rintro ⟨c,hc⟩
  have he : (N:ℤ) * c = 0 := by simpa [hc,nsmul_eq_mul] using hm
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  apply hne
  funext i
  simp [hc,(mul_eq_zero.mp he).resolve_left hn]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
