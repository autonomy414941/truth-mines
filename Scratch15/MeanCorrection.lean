import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace Projection.MeanCorrection

variable {K : Type*} [Field K]

def W (Q D G J : K) := ((1-Q)*J+Q*G)/(1-Q*(1-D))

theorem fixed_mean (Q D J : K) (h : 1-Q*(1-D) ≠ 0) :
    W Q D (D*J) J = J := by unfold W; field_simp; ring

theorem affine_part (Q D M J : K) (h : 1-Q*(1-D) ≠ 0) :
    W Q D (D*M) J - M = (1-Q)/(1-Q*(1-D))*(J-M) := by
  unfold W
  field_simp
  ring

theorem frequency (qD X K₁ V : K) :
    (1-qD)*(1+(X-1)*(K₁+V))-(1-qD*X) =
    (X-1)*(qD+(1-qD)*K₁+(1-qD)*V) := by ring

theorem polar_cancel (Q D A : K) (h : 1-Q ≠ 0) :
    (1-Q)/(1-Q*(1-D))*((A/(1-Q))-1) = (A-1+Q)/(1-Q*(1-D)) := by
  by_cases he : 1-Q*(1-D)=0
  · simp [he]
  field_simp
  ring

def c (q : K) (d : ℕ) := ∑ i ∈ Finset.range d, q^i

theorem step (q : K) (d : ℕ) :
    c q (d+1) = q*c q d + 1 := by
  unfold c
  rw [Finset.sum_range_succ']
  simp [Finset.mul_sum,pow_succ,mul_comm]

/-- The completed first Fourier residue. m+1 is the embedding degree.
N and P are the normalized unmarked means in degrees m+1 and m. -/
theorem at_pole (q Y P N : K) (hy : Y ≠ 0) (hN : N ≠ 0) (m : ℕ) :
    c q (m+1)*(1-q/Y+q/Y*(1-Y^(m+1))*P/N)-1+q^(m+1)/Y =
      q*(c q m*(Y-1)*N+c q (m+1)*(1-Y^(m+1))*P)/(Y*N) := by
  have he : q*c q (m+1) = q*c q m + q^(m+1) := by
    unfold c
    rw [Finset.sum_range_succ, pow_succ]
    ring
  field_simp
  linear_combination N*Y*(step q m) - N*he
end Projection.MeanCorrection
