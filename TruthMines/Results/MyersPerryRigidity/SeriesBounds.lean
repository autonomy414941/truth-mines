module
public import TruthMines.Results.MyersPerryRigidity.RegularPrincipal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Uniform polynomial growth and summable exponential weights for scalar families. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

variable {U : Set Vec5} {f g : ℕ → Scalar}

/-- Bounds are local in space but uniform in the number of return steps. -/
def polynomial (U : Set Vec5) (f : ℕ → Scalar) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n x, x ∈ U → |f n x| ≤ C * ((n:ℝ)+1)^d

theorem polynomial.congr (h : polynomial U f) (he : ∀ n, EqOn (g n) (f n) U) :
    polynomial U g := by
  obtain ⟨C,d,hC,hh⟩ := h
  exact ⟨C,d,hC,fun n x hx => (congrArg abs (he n hx)).trans_le (hh n x hx)⟩

theorem polynomial.add (h : polynomial U f) (k : polynomial U g) :
    polynomial U (fun n x => f n x + g n x) := by
  obtain ⟨C,d,hC,hh⟩ := h
  obtain ⟨B,e,hB,hk⟩ := k
  refine ⟨C+B,max d e,add_nonneg hC hB,fun n x hx => ?_⟩
  have h₁ : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hh _ _ hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (le_max_left _ _)) hC))
    ((hk _ _ hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (le_max_right _ _)) hB)))

theorem polynomial.mul (h : polynomial U f) (k : polynomial U g) :
    polynomial U (fun n x => f n x * g n x) := by
  obtain ⟨C,d,hC,hh⟩ := h
  obtain ⟨B,e,hB,hk⟩ := k
  refine ⟨C*B,d+e,mul_nonneg hC hB,fun n x hx => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hh _ _ hx) (hk _ _ hx) (abs_nonneg _) (by positivity)

def majorant (U : Set Vec5) (f : ℕ → Scalar) :=
  ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, x ∈ U → |f n x| ≤ u n

theorem majorant.congr (h : majorant U f) (he : ∀ n, EqOn (g n) (f n) U) : majorant U g := by
  obtain ⟨u,hu,hh⟩ := h
  exact ⟨u,hu,fun n x hx => (congrArg abs (he n hx)).trans_le (hh n x hx)⟩

theorem discounted (hf : polynomial U f) {c : ℝ} (hc : 0 < c)
    (hg : ∀ n x, x ∈ U → g n x ≤ -c * n) :
    majorant U (fun n x => Real.exp (g n x) * f n x) := by
  obtain ⟨C,d,hC,h⟩ := hf
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hc)
  refine ⟨fun n => Real.exp (-c*n) * (C*((n:ℝ)+1)^d),?_,fun n x hx => ?_⟩
  · apply (hs.mul_left (C*Real.exp c)).congr
    intro n
    simp only [Nat.cast_add,Nat.cast_one]
    rw [mul_mul_mul_comm C,← Real.exp_add,show c + -c*((n:ℝ)+1) = -c*n by ring]
    ring
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (hg n x hx)) (h n x hx) (abs_nonneg _) (by positivity)

end Discount

end TruthMines.Results.MyersPerryRigidity
