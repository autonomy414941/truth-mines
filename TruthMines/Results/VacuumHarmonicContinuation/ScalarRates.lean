module

public import TruthMines.Results.VacuumHarmonicContinuation.NormAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # One-variable operations on frame derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {f k : V → ℝ} {x y : ℝ}

theorem along_of_eventual (hf : Rate g p d f x) (he : f =ᶠ[𝓝 p] k) :
    Rate g p d k x := by
  refine ⟨hf.regular.congr_of_eventuallyEq he.symm,?_⟩
  rw [← hf.rate]
  simp only [derivAlong,pderivE4,he.fderiv_eq]

theorem along_smul (hf : Rate g p d f x) (hk : ContDiffAt ℝ 1 k p)
    (he : HasFDerivAt k (y • fderiv ℝ f p) p) : Rate g p d k (y*x) := by
  refine ⟨hk,?_⟩
  rw [← hf.rate]
  simp only [derivAlong,pderivE4,he.fderiv,smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem along_log (hf : Rate g p d f x) (h : f p ≠ 0) :
    Rate g p d (fun q => Real.log (f q)) ((f p)⁻¹*x) :=
  along_smul hf (hf.regular.log h) (hf.diff.hasFDerivAt.log h)

theorem along_sqrt (hf : Rate g p d f x) (h : f p ≠ 0) :
    Rate g p d (fun q => Real.sqrt (f q)) (1 / (2 * Real.sqrt (f p)) * x) :=
  along_smul hf (hf.regular.sqrt h) (hf.diff.hasFDerivAt.sqrt h)

theorem along_exp (hf : Rate g p d f x) :
    Rate g p d (fun q => Real.exp (f q)) (Real.exp (f p) * x) :=
  along_smul hf hf.regular.exp hf.diff.hasFDerivAt.exp

theorem along_pow (hf : Rate g p d f x) (n : ℕ) :
    Rate g p d (fun q => f q ^ n) (n * f p ^ (n-1) * x) := by
  simpa only [nsmul_eq_mul] using along_smul hf (hf.regular.pow n) (hf.diff.hasFDerivAt.pow n)

theorem along_inv (hf : Rate g p d f x) (h : f p ≠ 0) :
    Rate g p d (fun q => (f q)⁻¹) (-(f p)⁻¹^2*x) := by
  have hk := hf.regular.inv h
  have ht := hf.mul (show Rate g p d (fun q => (f q)⁻¹) _ from ⟨hk,rfl⟩)
  have he : (fun q => f q * (f q)⁻¹) =ᶠ[𝓝 p] (fun _ => 1) :=
    (hf.diff.continuousAt.eventually_ne h).mono fun _ h' => mul_inv_cancel₀ h'
  have hx := (along_of_eventual ht he).rate.symm.trans (Rate.const g p d 1).rate
  refine ⟨hk,?_⟩
  apply mul_left_cancel₀ h
  have h' : f p * (-(f p)⁻¹ ^ 2 * x) = -(x * (f p)⁻¹) := by field_simp
  rw [h']
  linarith only [hx]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
