module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonReversalCharges
import Mathlib.Tactic

/-! # Canonical model existence at all actual horizon-flux ratios

This existence result covers both horizon orientations, both spin signs
and the equal-flux, zero-spin limits. It makes no assertion about
uniqueness of arbitrary off-family solutions. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

private theorem ordered_zero_model(Λ q:ℝ)(hΛ:0<Λ)(q0:0<q)(q1:q<1):
    ∃ S:Space,∃ M:SubextremalKerrDeSitterParams,S.Λ=Λ∧actualRatio S=q∧
      (∀ x∈Ioo 0 Real.pi,S.komarAngularMomentumSlice x=0)∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M):=by
  obtain ⟨M,l,s,r⟩:=canonical_zero_parameter_exists Λ q hΛ q0 q1
  obtain ⟨C⟩:=radialClock_exists M
  obtain ⟨D⟩:=ModelRealization.Kerr.angleClock_exists M
  let h:=ModelRealization.Kerr.model_einstein M C D
  exact ⟨ModelRealization.Kerr.realized M C D h,M,l,
    (CanonicalFlux.Kerr.actual_model_ratio M C D).trans r,
    fun x hx=>(ModelRealization.Kerr.komar M C D h hx).trans s,
    ⟨ModelRealization.Kerr.equivariantIsometry M C D h⟩⟩

theorem ordered_model(Λ J q:ℝ)(hΛ:0<Λ)(q0:0<q)(q1:q<1)
    (hMax:Λ*|J|<(1/4:ℝ)*ultracoldP):
    ∃ S:Space,∃ M:SubextremalKerrDeSitterParams,S.Λ=Λ∧actualRatio S=q∧
      (∀ x∈Ioo 0 Real.pi,S.komarAngularMomentumSlice x=J)∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M):=by
  by_cases h:J=0
  · rw [h]
    exact ordered_zero_model Λ q hΛ q0 q1
  · exact canonical_ordered_flux_model Λ J q hΛ h hMax q0 q1

private theorem reversed_x {x:ℝ}(hx:x∈Ioo 0 Real.pi):
    Real.pi-x∈Ioo 0 Real.pi:=⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem canonical_unequal_flux_model(Λ J q:ℝ)(hΛ:0<Λ)(q0:0<q)(q1:q≠1)
    (hMax:Λ*|J|<(1/4:ℝ)*ultracoldP):
    ∃ S:Space,∃ M:SubextremalKerrDeSitterParams,S.Λ=Λ∧actualRatio S=q∧
      (∀ x∈Ioo 0 Real.pi,S.komarAngularMomentumSlice x=J)∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M):=by
  rcases lt_or_gt_of_ne q1 with lt|gt
  · exact ordered_model Λ J q hΛ q0 lt hMax
  · have qi:q⁻¹<1:=(inv_lt_one_of_one_lt₀ gt)
    have hm:Λ*|-J|<(1/4:ℝ)*ultracoldP:=by simpa only [abs_neg] using hMax
    obtain ⟨S,M,l,r,j,⟨A⟩⟩:=ordered_model Λ (-J) q⁻¹ hΛ (inv_pos.mpr q0) qi hm
    refine ⟨HorizonReversal.swap S,M,l,?_,?_,⟨HorizonReversal.swappedIsometry A⟩⟩
    · rw [HorizonReversal.swapped_ratio,r,inv_inv]
    · intro x hx
      rw [HorizonReversal.swapped_komar,j _ (reversed_x hx),neg_neg]

theorem canonical_equal_flux_model_signed(Λ J:ℝ)(hΛ:0<Λ)
    (hMax:Λ*|J|<(1/4:ℝ)*ultracoldP):
    ∃ S:Space,∃ Q:KerrNariaiParams,S.Λ=Λ∧actualRatio S=1∧
      (∀ x∈Ioo 0 Real.pi,S.komarAngularMomentumSlice x=J)∧
      Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q):=by
  by_cases h:0≤J
  · exact canonical_equal_flux_model Λ J hΛ h (by simpa only [abs_of_nonneg h] using hMax)
  · have Jneg:J<0:=lt_of_not_ge h
    obtain ⟨S,Q,l,r,j,⟨A⟩⟩:=canonical_equal_flux_model Λ (-J) hΛ (neg_pos.mpr Jneg).le
      (by simpa only [abs_of_neg Jneg] using hMax)
    refine ⟨HorizonReversal.swap S,Q,l,?_,?_,⟨HorizonReversal.swappedIsometry A⟩⟩
    · rw [HorizonReversal.swapped_ratio,r,inv_one]
    · intro x hx
      rw [HorizonReversal.swapped_komar,j _ (reversed_x hx),neg_neg]

end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
