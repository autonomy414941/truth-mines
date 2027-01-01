/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicCascadeDiffusiveWindow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Conditional summability conclusion of the repaired window estimate

The finite spectral measures, the genuine local-mass hypothesis and
the physical Chebyshev bound are separate explicit inputs. The source
does not prove the interacting Wilson local-mass hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set MeasureTheory Polynomial

namespace TruthMines.Results.YangMills4DMassGap

/-- If the actual reduction bounds the square of each positive weight
by the L-weighted cascade integral, the local diffusive-window condition
with exponent at most two forces reciprocal nonsummability. No claim
that the Wilson weights meet these premises is made here. -/
theorem dyadic_diffusive_window_reduction {c ε C0 α p:ℝ}
    (hc:0<c)(hε:0<ε)(hC0:0≤C0)(hp:0≤p)(hα:α≤2):
    ∃ A>0,∃ C>0,∀ (cap:ℕ→ℕ)(ν:ℕ→Measure ℝ) [∀m,IsFiniteMeasure (ν m)]
      (K:ℕ→ℝ),
      (∀m,0<K m)→
      (∀m,c/((2:ℝ)^(m+2))^2≤1/2)→
      (∀m,cascadeFirstCap c ((2:ℝ)^(m+2)) (cap m))→
      (∀m,(ν m).real (Icc (0:ℝ) (1/2))≤2304*((2:ℝ)^(m+2))^7)→
      (∀m,∀t∈Icc (0:ℝ) (A*(Real.log ((2:ℝ)^(m+2)))^4),
        (ν m).real (Icc 0 (t/((2:ℝ)^(m+2))^2))≤
          C0*(Real.log ((2:ℝ)^(m+2)))^α/((2:ℝ)^(m+2))*(1+t)^p)→
      (∀m,(K m)^2≤(2:ℝ)^(m+2)*(∫s in Icc (0:ℝ) (1/2),
        |(cascadePolynomial c ε ((2:ℝ)^(m+2)) (cap m)).eval (1-s)|^2 ∂ν m))→
      (∀m,(K m)^2≤C*(Real.log ((2:ℝ)^(m+2)))^α)∧¬Summable (fun m=>(K m)⁻¹):=by
  obtain ⟨A,hA,C,hC,hwindow⟩:=cascade_diffusive_window_weight (α:=α) hc hε hC0 hp
  refine ⟨A,hA,C+1,by linarith,?_⟩
  intro cap ν inst K hK hscale hcap htot hlocal hreduce
  have hbound(m:ℕ):(K m)^2≤(C+1)*(Real.log ((2:ℝ)^(m+2)))^α:=by
    have hL:Real.exp 1≤(2:ℝ)^(m+2):=by
      calc
        _≤4:=Real.exp_one_lt_three.le.trans (by norm_num)
        _=(2:ℝ)^2:=by norm_num
        _≤_:=pow_le_pow_right₀ (by norm_num) (by omega)
    have H:=hwindow ((2:ℝ)^(m+2)) hL (hscale m) (cap m) (hcap m)
      (ν m) (htot m) (hlocal m)
    have hlog:0≤Real.log ((2:ℝ)^(m+2)):=Real.log_nonneg (one_le_pow₀ (by norm_num))
    exact ((hreduce m).trans H).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hlog _))
  exact ⟨hbound,dyadic_reciprocal_not_summable hα (by linarith) K hK hbound⟩

end TruthMines.Results.YangMills4DMassGap
