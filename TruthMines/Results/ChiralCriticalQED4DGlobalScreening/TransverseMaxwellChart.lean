/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TransverseMaxwellModes
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.DiagonalMaxwellChart

/-! # Separately diagonalized physical and gauge-fixing actions -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

abbrev PhysicalGaussianIndex (L : Fin 4→ℕ) [∀ μ, NeZero (L μ)] :=
  TransverseMaxwellIndex L ⊕ SiteDivergenceIndex L

abbrev PhysicalGaussianChart (L : Fin 4→ℕ) [∀ μ, NeZero (L μ)] :=
  (Fin 4→ℝ) × (PhysicalGaussianIndex L→ℝ)

def transverseMaxwellChart (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L)) :
    PhysicalGaussianChart L ≃ₗ[ℝ] NoncompactGaugeConfig L :=
  (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _)
    ((LinearEquiv.sumArrowLequivProdArrow (TransverseMaxwellIndex L) (SiteDivergenceIndex L) ℝ ℝ).trans
      ((LinearEquiv.prodCongr ((WithLp.linearEquiv 2 ℝ (TransverseMaxwellIndex L→ℝ)).symm.trans
        b.repr.symm.toLinearEquiv) (divergenceGaussianChart L)).trans meanZeroTransverseEquiv.symm))).trans
    (harmonicMeanEquiv L).symm

def transverseChartField (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L))
    (z : PhysicalGaussianChart L) : transverseMeanZeroLink L :=
  b.repr.symm (WithLp.toLp 2 (fun i ↦ z.2 (Sum.inl i)))

def transverseChartDivergence (z : PhysicalGaussianChart L) : SiteZeroMean L :=
  divergenceGaussianChart L (fun i ↦ z.2 (Sum.inr i))

theorem transverseMaxwellChart_apply
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L))
    (z : PhysicalGaussianChart L) :
    transverseMaxwellChart b z = harmonicEmbedding L z.1 +
      (WithLp.ofLp (transverseChartField b z : LinkEuclidean L)+
        gaugeGradient ((siteLaplacianEquiv L).symm (transverseChartDivergence z) : Site4D L→ℝ)) := rfl

theorem transverseMaxwellChart_mean
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L)) (z : PhysicalGaussianChart L) :
    harmonicMean L (transverseMaxwellChart b z)=z.1 := by
  rw [transverseMaxwellChart_apply,map_add,harmonicMean_embedding,map_add,
    transverseMeanZeroLink_mean,harmonicMean_gradient,zero_add,add_zero]

theorem transverseMaxwellChart_domain (e₀ : ℝ)
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L)) (z : PhysicalGaussianChart L) :
    transverseMaxwellChart b z∈zeroModeDomain L e₀ ↔ z.1∈harmonicBox L e₀ := by
  change (∀ μ, harmonicMean L (transverseMaxwellChart b z) μ ∈ _) ↔ _
  rw [transverseMaxwellChart_mean]
  simp [harmonicBox,Set.mem_pi]

theorem transverseMaxwellChart_action
    (a : TransverseMaxwellIndex L→ℝ)
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L))=
      ∑ i,a i*y i^2)
    (z : PhysicalGaussianChart L) :
    maxwellAction (transverseMaxwellChart b z)=∑ i,a i*(z.2 (Sum.inl i))^2 := by
  unfold maxwellAction
  have hF (μ ν : Fin 4) (x : Site4D L) : fieldStrength (transverseMaxwellChart b z) μ ν x =
      fieldStrength (WithLp.ofLp (transverseChartField b z : LinkEuclidean L)) μ ν x := by
    rw [transverseMaxwellChart_apply,fieldStrength_add,fieldStrength_add,
      show fieldStrength (harmonicEmbedding L z.1) μ ν x=0 from fieldStrength_harmonic z.1 μ ν x,
      fieldStrength_gradient_zero,add_zero,zero_add]
  simp_rw [hF]
  exact hQ (fun i ↦ z.2 (Sum.inl i))

theorem transverseMaxwellChart_gauge (ξ : ℝ)
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L))
    (z : PhysicalGaussianChart L) :
    gaugeFixingAction ξ (transverseMaxwellChart b z)=(ξ/2)*∑ i,(z.2 (Sum.inr i))^2 := by
  have hd (x : Site4D L) : gaugeDivergence (transverseMaxwellChart b z) x=(transverseChartDivergence z).val x := by
    rw [transverseMaxwellChart_apply,gaugeDivergence_add,gaugeDivergence_add,
      show gaugeDivergence (harmonicEmbedding L z.1) x=0 from gaugeDivergence_harmonic z.1 x,congrFun (transverseMeanZeroLink_divergence (transverseChartField b z)) x,
      Pi.zero_apply,zero_add,zero_add]
    exact congrFun (congrArg Subtype.val ((siteLaplacianEquiv L).apply_symm_apply (transverseChartDivergence z))) x
  unfold gaugeFixingAction
  simp_rw [hd,transverseChartDivergence,divergenceGaussianChart_norm_sq]

theorem transverseMaxwellChart_total (ξ : ℝ)
    (a : TransverseMaxwellIndex L→ℝ)
    (b : OrthonormalBasis (TransverseMaxwellIndex L) ℝ (transverseMeanZeroLink L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L))=
      ∑ i,a i*y i^2)
    (z : PhysicalGaussianChart L) :
    maxwellAction (transverseMaxwellChart b z)+gaugeFixingAction ξ (transverseMaxwellChart b z)=
      ∑ i, (Sum.elim a (fun _ : SiteDivergenceIndex L ↦ ξ/2) i)*(z.2 i)^2 := by
  rw [transverseMaxwellChart_action a b hQ,transverseMaxwellChart_gauge,Fintype.sum_sum_type,Finset.mul_sum]
  rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
