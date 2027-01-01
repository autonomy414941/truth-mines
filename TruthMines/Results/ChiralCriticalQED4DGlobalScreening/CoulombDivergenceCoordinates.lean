/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombGaugeEquivalence
import Mathlib.Tactic.Abel

/-!
# Exact Coulomb coordinates with independent divergence

Instead of an informal integration over the gauge orbit, the
specified finite link space is linearly identified with the actual
two-cut Coulomb subspace and an independent mean-zero divergence
field. The zero-mode condition and all curvatures are independent
of this second coordinate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev CoulombDivergenceSpace (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) (M : ℕ) :=
  twoCutCoulomb (L := L) α M × SiteZeroMean L

/-- The exact linear shear replacing the original gauge-potential
coordinate by the actual divergence. -/
def coulombDivergenceShear (α : Fin 4) (M : ℕ) :
    CoulombDivergenceSpace L α M ≃ₗ[ℝ] CoulombDivergenceSpace L α M where
  toFun z := (z.1, (siteLaplacianEquiv L).symm z.2 - gaugePotential L z.1.val)
  invFun z := (z.1, siteLaplacianEquiv L (z.2 + gaugePotential L z.1.val))
  left_inv z := by
    apply Prod.ext
    · rfl
    · change siteLaplacianEquiv L ((siteLaplacianEquiv L).symm z.2 -
        gaugePotential L z.1.val + gaugePotential L z.1.val) = z.2
      rw [sub_add_cancel, LinearEquiv.apply_symm_apply]
  right_inv z := by
    apply Prod.ext
    · rfl
    · change (siteLaplacianEquiv L).symm (siteLaplacianEquiv L
        (z.2 + gaugePotential L z.1.val)) - gaugePotential L z.1.val = z.2
      rw [LinearEquiv.symm_apply_apply, add_sub_cancel_right]
  map_add' z w := by
    apply Prod.ext
    · rfl
    · change (siteLaplacianEquiv L).symm (z.2 + w.2) -
        gaugePotential L (z.1.val + w.1.val) =
        ((siteLaplacianEquiv L).symm z.2 - gaugePotential L z.1.val) +
          ((siteLaplacianEquiv L).symm w.2 - gaugePotential L w.1.val)
      rw [map_add, map_add]
      abel
  map_smul' r z := by
    apply Prod.ext
    · rfl
    · change (siteLaplacianEquiv L).symm (r • z.2) -
        gaugePotential L (r • z.1.val) =
        r • ((siteLaplacianEquiv L).symm z.2 - gaugePotential L z.1.val)
      rw [map_smul, map_smul, smul_sub]

/-- Actual Coulomb gauge representative plus the uniquely chosen
gauge gradient with prescribed divergence. -/
def coulombDivergenceChart (α : Fin 4) (M : ℕ) :
    CoulombDivergenceSpace L α M ≃ₗ[ℝ] NoncompactGaugeConfig L :=
  (coulombDivergenceShear (L := L) α M).trans (twoCutCoulombEquiv α M)

theorem coulombDivergenceChart_apply (α : Fin 4) (M : ℕ) (z : CoulombDivergenceSpace L α M) :
    coulombDivergenceChart α M z =
      z.1.val + gaugeGradient (((siteLaplacianEquiv L).symm z.2 - gaugePotential L z.1.val :
        SiteZeroMean L) : Site4D L → ℝ) := rfl

/-- The divergence coordinate is precisely the actual finite lattice
divergence, not an auxiliary gauge observable. -/
theorem coulombDivergenceChart_divergence (α : Fin 4) (M : ℕ) (z : CoulombDivergenceSpace L α M) :
    zeroMeanDivergence L (coulombDivergenceChart α M z) = z.2 := by
  rw [coulombDivergenceChart_apply, map_add]
  have hG (w : SiteZeroMean L) : zeroMeanDivergence L (gaugeGradient w.val) = siteLaplacian L w := rfl
  rw [hG, map_sub]
  have hE : siteLaplacian L ((siteLaplacianEquiv L).symm z.2) = z.2 :=
    (siteLaplacianEquiv L).apply_symm_apply _
  rw [hE, ← hG]
  have hP : zeroMeanDivergence L (gaugeGradient (gaugePotential L z.1.val).val) =
      zeroMeanDivergence L z.1.val := by
    apply Subtype.ext
    exact divergence_gradient_gaugePotential z.1.val
  rw [hP]
  abel

theorem coulombDivergenceChart_gaugeAction (α : Fin 4) (M : ℕ) (ξ : ℝ)
    (z : CoulombDivergenceSpace L α M) :
    gaugeFixingAction ξ (coulombDivergenceChart α M z) =
      (ξ / 2 : ℝ) * ∑ x : Site4D L, z.2.val x ^ 2 := by
  have h : gaugeDivergence (coulombDivergenceChart α M z) = z.2.val :=
    congrArg Subtype.val (coulombDivergenceChart_divergence α M z)
  simp only [gaugeFixingAction, h]

theorem coulombDivergenceChart_fieldStrength (α : Fin 4) (M : ℕ) (z : CoulombDivergenceSpace L α M)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (coulombDivergenceChart α M z) μ ν x = fieldStrength z.1.val μ ν x := by
  rw [coulombDivergenceChart_apply, fieldStrength_add_gradient]

theorem coulombDivergenceChart_maxwellAction (α : Fin 4) (M : ℕ) (z : CoulombDivergenceSpace L α M) :
    maxwellAction (coulombDivergenceChart α M z) = maxwellAction z.1.val := by
  simp only [maxwellAction, coulombDivergenceChart_fieldStrength]

theorem coulombDivergenceChart_harmonicMean (α : Fin 4) (M : ℕ) (z : CoulombDivergenceSpace L α M) :
    harmonicMean L (coulombDivergenceChart α M z) = harmonicMean L z.1.val := by
  rw [coulombDivergenceChart_apply, map_add, harmonicMean_gradient, add_zero]

theorem coulombDivergenceChart_zeroModeDomain (α : Fin 4) (M : ℕ) (e₀ : ℝ)
    (z : CoulombDivergenceSpace L α M) :
    coulombDivergenceChart α M z ∈ zeroModeDomain L e₀ ↔ z.1.val ∈ zeroModeDomain L e₀ := by
  rw [zeroModeDomain_iff_harmonicMean, zeroModeDomain_iff_harmonicMean,
    coulombDivergenceChart_harmonicMean]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
