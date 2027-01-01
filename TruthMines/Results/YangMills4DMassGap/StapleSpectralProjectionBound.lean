/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.FourteenColorSweepComparison
import Mathlib.Tactic

/-! # Spectral-projection estimate for a color-additive observable

This is the Hilbert-space implication of the centered staple
decomposition. The projection must really act in a low-energy
subspace, and the exact color additivity identities are explicit
inputs. No estimate on the interacting spectral distribution is
asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset ContinuousLinearMap
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_projection_left {p:H→L[ℂ]H}(hp:IsStarProjection p)(x y:H):
    ⟪p x,y⟫_ℂ=⟪p x,p y⟫_ℂ:=by
  have h:=congrArg star (projection_inner_defect hp y x)
  change (starRingEnd ℂ) ⟪y,p x⟫_ℂ=(starRingEnd ℂ) ⟪p y,p x⟫_ℂ at h
  simpa only [inner_conj_symm] using h

/-- The color-additive operator pairing is bounded by the product of
the two actual color energies. -/
theorem color_additive_pairing_sq (S:FourteenColorSweep H)(A f:H)
    (hAdd:S.dirichlet A=∑j∈range 14,(1-sweepLayer S.projection S.size j) A):
    ‖⟪S.dirichlet A,f⟫_ℂ‖^2≤S.colorEnergy A*S.colorEnergy f:=by
  let Q:=sweepLayer S.projection S.size
  have hQ:=sweep_layers_starProjections _ _ _ S.starProjection S.layerCommutes
  have hPair:⟪S.dirichlet A,f⟫_ℂ=∑j∈range 14,⟪A-Q j A,f-Q j f⟫_ℂ:=by
    rw [hAdd,sum_inner]
    refine sum_congr rfl (fun j hj=>?_)
    have h:=inner_projection_left (hQ j (mem_range.mp hj)).one_sub A f
    simpa only [sub_apply,one_apply_eq_self] using h
  rw [hPair]
  have H1:‖∑j∈range 14,⟪A-Q j A,f-Q j f⟫_ℂ‖≤
      ∑j∈range 14,‖A-Q j A‖*‖f-Q j f‖:=
    (norm_sum_le _ _).trans (sum_le_sum fun j _=>norm_inner_le_norm (𝕜:=ℂ) _ _)
  calc
    _≤(∑j∈range 14,‖A-Q j A‖*‖f-Q j f‖)^2:=pow_le_pow_left₀ (norm_nonneg _) H1 2
    _≤_:=sum_mul_sq_le_sq_mul_sq _ _ _

/-- The exact conditional form of the radial reconstruction estimate
(8.3). Here p is an actual orthogonal projection whose range has
quadratic-form energy at most s times the squared norm. -/
theorem staple_low_projection_bound (S0 S1:FourteenColorSweep H)(A R:H)
    (p:H→L[ℂ]H)(hp:IsStarProjection p){s:ℝ}(hs:0≤s)
    (hColor:∀f:H,S0.colorEnergy f=S1.colorEnergy f)
    (hDecomp:S0.dirichlet A=(4:ℂ) • (A-R))
    (hAdd:S0.dirichlet A=∑j∈range 14,(1-sweepLayer S0.projection S0.size j) A)
    (hEnergy:S0.colorEnergy A=sweepQuadratic S0.dirichlet A)
    (hLow:∀f:H,p f=f→sweepQuadratic (twoSweepDefect S0.operator S1.operator) f≤s*‖f‖^2):
    |‖p A‖-‖p R‖|≤Real.sqrt (210*s*sweepQuadratic S0.dirichlet A)/4:=by
  let f:=p (A-R)
  have hf:p f=f:=by
    have H:=congrArg (fun T:H→L[ℂ]H=>T (A-R)) hp.isIdempotentElem.eq
    exact H
  have hLowf:=hLow f hf
  have hColorf:=fourteen_color_common_energy_bound S0 S1 f (hColor f)
  have hDA:0≤sweepQuadratic S0.dirichlet A:=sweepQuadratic_nonneg S0.dirichlet_nonneg _
  have hB:=color_additive_pairing_sq S0 A f hAdd
  rw [hEnergy,hDecomp] at hB
  have heq:⟪A-R,f⟫_ℂ=⟪f,f⟫_ℂ:=projection_inner_defect hp (A-R) (A-R)
  rw [inner_smul_left,heq,inner_self_eq_norm_sq_to_K] at hB
  norm_num [norm_mul,norm_pow] at hB
  let E:=sweepQuadratic S0.dirichlet A
  have hSq:16*‖f‖^4≤(210*s*E)*‖f‖^2:=by
    calc
      _≤E*S0.colorEnergy f:=by convert hB using 1; ring
      _≤E*(210*(s*‖f‖^2)):=mul_le_mul_of_nonneg_left
        (hColorf.trans (mul_le_mul_of_nonneg_left hLowf (by norm_num))) hDA
      _=_:=by ring
  have hE:0≤210*s*E:=by positivity
  have hn:‖f‖≤Real.sqrt (210*s*E)/4:=by
    by_cases hz:‖f‖=0
    · rw [hz];positivity
    · have hnpos:0<‖f‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hh:16*‖f‖^2*(‖f‖^2)≤(210*s*E)*(‖f‖^2):=by linarith only [hSq,show 16*‖f‖^4=16*‖f‖^2*‖f‖^2 by ring]
      have hcan:=le_of_mul_le_mul_right hh (sq_pos_of_pos hnpos)
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hE]
      nlinarith only [hcan]
  have hRev:|‖p A‖-‖p R‖|≤‖f‖:=by
    unfold f
    rw [map_sub]
    exact abs_norm_sub_norm_le _ _
  exact hRev.trans hn

end TruthMines.Results.YangMills4DMassGap
