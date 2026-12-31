/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellGaussianChart
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.SiteDivergenceGaussian

/-!
# The transverse, nonconstant Maxwell modes

The harmonic mean and the actual mean-zero divergence give independent coordinates.
The remaining subspace has dimension three times the number of nonconstant site
modes, and the Maxwell action is positive definite on exactly that subspace.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped RealInnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Both conditions are actual equations on the frozen link field. -/
def transverseMeanZeroLink (L : Fin 4→ℕ) [∀ μ, NeZero (L μ)] :
    Submodule ℝ (LinkEuclidean L) :=
  meanZeroLinkEuclidean L ⊓
    ((gaugeDivergenceLinear L).comp (WithLp.linearEquiv 2 ℝ (NoncompactGaugeConfig L)).toLinearMap).ker

theorem transverseMeanZeroLink_mean (A : transverseMeanZeroLink L) :
    harmonicMean L (WithLp.ofLp (A : LinkEuclidean L))=0 :=
  A.property.1

theorem transverseMeanZeroLink_divergence (A : transverseMeanZeroLink L) :
    gaugeDivergence (WithLp.ofLp (A : LinkEuclidean L))=0 :=
  A.property.2

/-- The inverse Poisson equation separates the longitudinal component
from the nonconstant transverse component. -/
def meanZeroTransverseEquiv :
    (harmonicMean L).ker ≃ₗ[ℝ] transverseMeanZeroLink L × SiteZeroMean L where
  toFun A := (⟨WithLp.toLp 2 (transverseProjection L A.val),
    ⟨(harmonicMean_transverseProjection A.val).trans A.property,
      divergence_transverseProjection A.val⟩⟩,zeroMeanDivergence L A.val)
  invFun p := ⟨WithLp.ofLp (p.1 : LinkEuclidean L)+
      gaugeGradient ((siteLaplacianEquiv L).symm p.2 : Site4D L→ℝ),by
    change harmonicMean L (_+gaugeGradient _)=0
    rw [map_add,transverseMeanZeroLink_mean,harmonicMean_gradient,add_zero]⟩
  left_inv A := by
    apply Subtype.ext
    change transverseProjection L A.val+gaugeGradient (gaugePotential L A.val)=A.val
    rw [transverseProjection_apply,sub_add_cancel]
  right_inv p := by
    let B := WithLp.ofLp (p.1 : LinkEuclidean L)
    let χ := (siteLaplacianEquiv L).symm p.2
    have hB : zeroMeanDivergence L B=0 :=
      Subtype.ext (transverseMeanZeroLink_divergence p.1)
    have hχ : zeroMeanDivergence L (gaugeGradient χ)=p.2 := by
      exact (siteLaplacianEquiv L).apply_symm_apply p.2
    have hd : zeroMeanDivergence L (B+gaugeGradient χ)=p.2 := by rw [map_add,hB,hχ,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      apply WithLp.ofLp_injective 2
      change transverseProjection L (B+gaugeGradient χ)=B
      have hpot : gaugePotential L (B+gaugeGradient χ)=χ := by
        change (siteLaplacianEquiv L).symm (zeroMeanDivergence L (B+gaugeGradient χ))=χ
        rw [hd]
      rw [transverseProjection_apply,hpot,add_sub_cancel_right]
    · exact hd
  map_add' A B := by
    apply Prod.ext
    · apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact map_add (transverseProjection L) A.val B.val
    · exact map_add (zeroMeanDivergence L) A.val B.val
  map_smul' r A := by
    apply Prod.ext
    · apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact map_smul (transverseProjection L) r A.val
    · exact map_smul (zeroMeanDivergence L) r A.val

theorem siteZeroMean_finrank :
    Module.finrank ℝ (SiteZeroMean L)+1=Fintype.card (Site4D L) := by
  classical
  have hs : Function.Surjective (siteSum L) := by
    intro y
    refine ⟨fun x ↦ if x=0 then y else 0,?_⟩
    change (∑ x : Site4D L, if x=0 then y else 0)=y
    simp
  have h := (siteSum L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at h
  simpa [add_comm] using h

theorem transverseMeanZeroLink_finrank :
    Module.finrank ℝ (transverseMeanZeroLink L)=3*(Fintype.card (Site4D L)-1) := by
  have h₁ := (harmonicMeanEquiv L).finrank_eq
  have h₂ := (meanZeroTransverseEquiv (L := L)).finrank_eq
  have h₃ := siteZeroMean_finrank (L := L)
  have hcard : 0<Fintype.card (Site4D L) := Fintype.card_pos
  have hA : Module.finrank ℝ (NoncompactGaugeConfig L)=Fintype.card (Site4D L)*4 := by
    change Module.finrank ℝ (Link4D L→ℝ)=_
    rw [Module.finrank_pi_fintype]
    simp [Link4D]
  have hH : Module.finrank ℝ (Fin 4→ℝ)=4 := by simp
  rw [hA,Module.finrank_prod,hH] at h₁
  rw [Module.finrank_prod] at h₂
  change Module.finrank ℝ (SiteZeroMean L)+1 = Fintype.card (Site4D L) at h₃
  omega

abbrev TransverseMaxwellIndex (L : Fin 4→ℕ) [∀ μ, NeZero (L μ)] :=
  Fin (Module.finrank ℝ (transverseMeanZeroLink L))

def transverseMaxwellMap :
    transverseMeanZeroLink L →L[ℝ] EuclideanSpace ℝ (MaxwellEnergyIndex L) :=
  ((maxwellSquareLinear 0).comp (transverseMeanZeroLink L).subtype).toContinuousLinearMap

theorem transverseMaxwellMap_norm_sq (A : transverseMeanZeroLink L) :
    ‖transverseMaxwellMap A‖^2=maxwellAction (WithLp.ofLp (A : LinkEuclidean L)) := by
  change ‖maxwellSquareLinear 0 (A : LinkEuclidean L)‖^2=_
  rw [maxwellSquareLinear_norm_sq 0 le_rfl]
  simp [gaugeFixingAction]

theorem transverseMaxwellMap_injective :
    Function.Injective (transverseMaxwellMap (L := L)) := by
  let d := (maxwellSquareLinear 0).comp (transverseMeanZeroLink L).subtype
  change Function.Injective d
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro A hA
  have h0 : transverseMaxwellMap A=0 := LinearMap.mem_ker.mp hA
  have hM := transverseMaxwellMap_norm_sq A
  rw [h0,norm_zero,zero_pow (by norm_num : 2≠0)] at hM
  have hD := transverseMeanZeroLink_divergence A
  have heq : ‖maxwellSquareLinear 1 (A : LinkEuclidean L)‖^2=0 := by
    rw [maxwellSquareLinear_norm_sq 1 zero_le_one,← hM]
    simp [gaugeFixingAction,hD]
  have hm := maxwellSquareLinear_zero_harmonic 1 zero_lt_one (A : LinkEuclidean L)
    (norm_eq_zero.mp ((sq_eq_zero_iff).mp heq))
  rw [transverseMeanZeroLink_mean,map_zero] at hm
  apply Subtype.ext
  exact WithLp.ofLp_injective 2 hm

theorem transverseMaxwell_positive_modes :
    ∃ (a : TransverseMaxwellIndex L→ℝ)
      (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L)),
      (∀ i, 0<a i) ∧
      ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L))=
        ∑ i,a i*y i^2 := by
  let d := transverseMaxwellMap (L := L)
  obtain ⟨a,b,ha,hs,hnorm⟩ := exists_nonnegative_norm_sq_modes d
  refine ⟨a,b,?_,?_⟩
  · intro i
    apply lt_of_le_of_ne (ha i)
    intro hz
    have hh : ‖d (b i)‖^2=⟪b i,d.adjoint (d (b i))⟫ :=
      d.apply_norm_sq_eq_inner_adjoint_right _
    rw [hs i,← hz,zero_smul,inner_zero_right] at hh
    have he : d (b i)=d 0 := by
      rw [map_zero]
      exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hh)
    exact (b.orthonormal.ne_zero i) (transverseMaxwellMap_injective he)
  · intro x
    rw [← transverseMaxwellMap_norm_sq]
    exact hnorm x

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
