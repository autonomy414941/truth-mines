module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickHamiltonianPhase
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Positive-frequency contractive approximations to complex transfer time

On the actual continuous functional calculus, Bernstein approximation converges
in operator norm at each strictly damped time. All degrees are contractions,
and each approximant has a finite positive-frequency decomposition with fixed
operators. No finite-dimensional or pure-point hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum

open ComplexTime CyclicSpectrum Filter StoneEvolution
open scoped Topology

/-- Positive frequency $-\log(\lambda)/(2\pi)$ of a nonzero transfer coordinate.
The value assigned to zero never contributes because its damped amplitude vanishes. -/
def frequency (s : unitInterval) : ℝ := -Real.log (s:ℝ)/(2*Real.pi)
theorem frequency_nonneg (s : unitInterval) : 0 ≤ frequency s :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos s.property.1 s.property.2))
    (by positivity)

/-- Transfer-coordinate function in the damped tube, continuous even at a zero atom. -/
def interiorPower (z : ℂ) (hz : 0 < z.re) : C(unitInterval,ℂ) :=
  ⟨fun s => ((s:ℝ):ℂ)^z,(Complex.continuous_ofReal_cpow_const hz).comp continuous_subtype_val⟩

theorem interiorPower_apply (z : ℂ) (hz : 0 < z.re) (s : unitInterval) :
    interiorPower z hz s = kernel z s := by
  change ((s:ℝ):ℂ)^z = _
  by_cases h : (s:ℝ) = 0
  · have hn : z ≠ 0 := fun h' => by simp [h'] at hz
    simp [h,kernel,Complex.zero_cpow hn]
  · rw [kernel,ite_eq_right h,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h),
      ← Complex.ofReal_log s.property.1, mul_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

theorem interior_calculus (z : ℂ) (hz : 0 < z.re) :
    calculus T hT hn (interiorPower z hz) = evolution T hT hn z := by
  ext x
  have h := evolution_continuous_weight T hT hn (show z ∈ closedHalf from hz.le)
    1 (interiorPower z hz) (fun s => by simp [interiorPower_apply]) x
  simpa using h.symm

def finiteEvolution (m : ℕ) (z : ℂ) (hz : 0 < z.re) : H →L[ℂ] H :=
  calculus T hT hn (bernsteinApproximation m (interiorPower z hz))

theorem finiteEvolution_converges (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun m => finiteEvolution T hT hn m z hz) atTop (𝓝 (evolution T hT hn z)) := by
  rw [← interior_calculus T hT hn z hz]
  exact (continuous_calculus T hT hn).continuousAt.tendsto.comp
    (bernsteinApproximation_uniform (interiorPower z hz))

theorem finiteEvolution_contracts (m : ℕ) (z : ℂ) (hz : 0 < z.re) :
    ‖finiteEvolution T hT hn m z hz‖ ≤ 1 := by
  apply (NonUnitalStarAlgHom.norm_apply_le (calculus T hT hn) _).trans
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro s
  rw [bernsteinApproximation.apply]
  calc
    _ ≤ ∑ k : Fin (m+1), ‖bernstein m k s • interiorPower z hz (bernstein.z k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k : Fin (m+1), bernstein m k s := by
      gcongr with k
      rw [norm_smul,Real.norm_of_nonneg bernstein_nonneg,interiorPower_apply]
      exact mul_le_of_le_one_right bernstein_nonneg (norm_kernel_le_one hz.le _)
    _ = 1 := bernstein.probability m s

/-- Real Fourier character with the normalization of Mathlib's forward transform. -/
def energyCharacter (t e : ℝ) : ℂ :=
  Complex.exp (((-2*Real.pi*t*e:ℝ):ℂ)*Complex.I)

theorem splitKernel (a t : ℝ) (s : unitInterval) :
    kernel ((a:ℂ)+(t:ℂ)*Complex.I) s = energyCharacter t (frequency s) * kernel (a:ℂ) s := by
  rw [kernel_add]
  by_cases h : (s:ℝ) = 0
  · simp [kernel,h]
  · have phase' : kernel ((t:ℂ)*Complex.I) s = energyCharacter t (frequency s) := by
      simp only [kernel,ite_eq_right h,energyCharacter]
      have hfreq : -2*Real.pi*t*frequency s = t*Real.log (s:ℝ) := by
        dsimp [frequency]
        field_simp [Real.pi_ne_zero]
      rw [hfreq]
      congr 1
      push_cast
      ring
    rw [phase',mul_comm]

/-- The same Bernstein basis operator for every complex time. -/
def nodeOperator (m : ℕ) (k : Fin (m+1)) : H →L[ℂ] H :=
  calculus T hT hn ((bernstein m k).realToRCLike ℂ)

theorem finite_expansion (m : ℕ) (z : ℂ) (hz : 0 < z.re) :
    finiteEvolution T hT hn m z hz =
      ∑ k : Fin (m+1), kernel z (bernstein.z k) • nodeOperator T hT hn m k := by
  let wt := fun k : Fin (m+1) => (bernstein m k).realToRCLike ℂ
  have e : bernsteinApproximation m (interiorPower z hz) =
      ∑ k : Fin (m+1), (interiorPower z hz (bernstein.z k)) • wt k := by
    ext u
    rw [bernsteinApproximation.apply,ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change bernstein m k u • (interiorPower z hz (bernstein.z k)) =
      (interiorPower z hz (bernstein.z k)) * ((bernstein m k u:ℝ):ℂ)
    rw [Complex.real_smul,mul_comm]
  change calculus T hT hn (bernsteinApproximation m (interiorPower z hz)) = _
  rw [e,map_sum]
  simp only [map_smul,interiorPower_apply,nodeOperator,wt]

variable {T hT hn} in
theorem finiteEvolution_modes (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ K : Fin (m+1) → H →L[ℂ] H, ∀ t : ℝ,
      finiteEvolution T hT hn m ((a:ℂ)+(t:ℂ)*Complex.I) (by simpa using ha) =
        ∑ k : Fin (m+1), energyCharacter t (frequency (bernstein.z k)) • K k := by
  refine ⟨fun k => kernel (a:ℂ) (bernstein.z k) • nodeOperator T hT hn m k,?_⟩
  intro t
  rw [finite_expansion]
  simp only [splitKernel,mul_smul]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
