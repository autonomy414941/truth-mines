/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.PositiveHeatFilter
import Mathlib.Tactic

/-! Exact finite propagation comparison using the square of a real polynomial. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency
section Propagation
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

omit [CompleteSpace H] in
/-- The propagation identity at zero is exact for any real
polynomial with the specified degree and constant coefficient. -/
theorem local_polynomial_inner (G:H→L[ℂ]H)(u v:H)(P:ℝ[X])(D:ℕ)
    (hP:P.eval 0=1)(hd:P.natDegree≤D)
    (hlocal:∀j,0<j→j≤D→⟪u,(G^j) v⟫_ℂ=0):
    ⟪u,(aeval G P) v⟫_ℂ=⟪u,v⟫_ℂ:=by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd) G]
  simp only [_root_.sum_apply,smul_apply,inner_sum]
  rw [Finset.sum_eq_single 0]
  · have H:P.coeff 0=1:=by rw [coeff_zero_eq_eval_zero,hP]
    simp [H]
  · intro j hj hj0
    have H:=hlocal j (Nat.pos_of_ne_zero hj0) (by have :=Finset.mem_range.mp hj;omega)
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,H,mul_zero]
  · simp

/-- The squared filter is nonnegative in its quadratic-form
representation. A commuting isometric shift costs no norm. -/
theorem local_filter_covariance (G:H→L[ℂ]H)(hG:IsSelfAdjoint G)
    (τ:H≃ₗᵢ[ℂ]H)(Y:H)(P:ℝ[X])(D:ℕ)(hP:P.eval 0=1)(hd:2*P.natDegree≤D)
    (hlocal:∀j,0<j→j≤D→⟪Y,(G^j) (τ Y)⟫_ℂ=0)
    (hcomm:∀x,τ ((aeval G P) x)=(aeval G P) (τ x)):
    (⟪Y,τ Y⟫_ℂ).re≤‖(aeval G P) Y‖^2:=by
  let R:H→L[ℂ]H:=aeval G P
  have hs:IsSelfAdjoint R:=by
    dsimp [R];rw [←cfc_polynomial _ _ hG];exact IsSelfAdjoint.cfc
  have hdeg:(P^2).natDegree≤D:=natDegree_pow_le.trans (by simpa [mul_comm] using hd)
  have H:=local_polynomial_inner G Y (τ Y) (P^2) D (by rw [eval_pow,hP,one_pow]) hdeg hlocal
  rw [map_pow,pow_two] at H
  change ⟪Y,R (R (τ Y))⟫_ℂ=⟪Y,τ Y⟫_ℂ at H
  rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,hs.star_eq,
    ←hcomm] at H
  rw [←H]
  exact (Complex.re_le_norm _).trans (by
    have H:=norm_inner_le_norm (𝕜:=ℂ) (R Y) (τ (R Y))
    simpa [τ.norm_map,pow_two] using H)

omit [CompleteSpace H] in
theorem polynomial_commutes_of_commutes (G:H→L[ℂ]H)(τ:H≃ₗᵢ[ℂ]H)
    (hcomm:∀x,τ (G x)=G (τ x))(P:ℝ[X])(x:H):
    τ ((aeval G P) x)=(aeval G P) (τ x):=by
  have Hpow:∀n:ℕ,∀y:H,τ ((G^n) y)=(G^n) (τ y):=by
    intro n
    induction n with
    | zero=>intro y;simp
    | succ n ih=>
      intro y
      rw [pow_succ',mul_apply_eq_comp,hcomm,
        ih,mul_apply_eq_comp]
  rw [aeval_eq_sum_range]
  simp only [_root_.sum_apply, smul_apply]
  change τ.toLinearMap (∑ j∈range (P.natDegree+1),P.coeff j • (G^j) x)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
  exact congrArg (fun z:H=>(P.coeff j:ℂ) • z) (Hpow j x)

end Propagation
end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
