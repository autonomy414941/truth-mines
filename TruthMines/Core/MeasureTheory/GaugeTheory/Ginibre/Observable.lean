module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.Correlation
public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.CenterDomination

/-!
# Ginibre domination of genuine center-covariant gauge observables

This is the common mechanism behind Wilson-loop comparison for the
standard SU(2) lattice gauge theory. The actual Haar numerator is averaged
over all center-link configurations and the finite signed correlation
comparison is applied before integrating over the remaining gauge variables.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory
open scoped BigOperators
open Ginibre

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The unnormalized expectation with respect to a weighted physical
Wilson law, before dividing by its positive partition function. -/
noncomputable def weightedNumerator (β : ℝ) (D W : GaugeConfig 2 L → ℝ) : ℝ :=
  ∫ U, D U * W U * twistedWeight β (fun _ => false) U ∂configHaar 2 L

theorem weightedNumerator_center_average (β : ℝ) (D W : GaugeConfig 2 L → ℝ)
    (hD : Continuous D) (hW : Continuous W)
    (ψ : CenterConfig L →* ℝ)
    (hinv : ∀ (s : Link4D L → Bool) U, D (flipConfig s U) = D U)
    (hcov : ∀ (s : CenterConfig L) U, W (flipConfig s.toAdd U) = ψ s * W U) :
    (Fintype.card (CenterConfig L) : ℝ) * weightedNumerator β D W =
      ∫ U, D U * Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) *
        W U * Ginibre.numerator faceCharacter ψ (coupling β U) ∂configHaar 2 L := by
  rw [weightedNumerator, integral_center_average
    (fun U => D U * W U * twistedWeight β (fun _ => false) U)
    ((hD.mul hW).mul (continuous_twistedWeight β _))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  unfold Ginibre.numerator
  change (∑ s : CenterConfig L, D (flipConfig s.toAdd U) * W (flipConfig s.toAdd U) *
      twistedWeight β (fun _ => false) (flipConfig s.toAdd U)) =
    D U * Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) * W U *
      ∑ s : CenterConfig L, ψ s * Real.exp (∑ p : Plaquette4D L, coupling β U p * faceCharacter p s)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hinv,hcov,weight_center_expansion]
  simp only [Ginibre.twist,sign_false,one_mul]
  ring

private theorem continuous_centerNumerator (β : ℝ) (ψ : CenterConfig L →* ℝ) :
    Continuous (fun U => Ginibre.numerator faceCharacter ψ (coupling β U)) := by
  unfold Ginibre.numerator coupling
  exact continuous_finsetSum _ fun s _ => continuous_const.mul
    (Real.continuous_exp.comp (continuous_finsetSum _ fun p _ =>
      (continuous_const.mul (SU2WilsonBessel.continuous_halfTrace.comp
        (continuous_plaquetteHolonomy p))).mul continuous_const))

/-- Exact comparison of the normalized gauge expectation of a
center-character covariant, unit-bounded continuous observable with that
same character's expectation in ferromagnetic Z2 gauge theory. The extra
density remains center-invariant and strictly positive. -/
theorem weightedObservable_ginibre (β : ℝ) (D W : GaugeConfig 2 L → ℝ)
    (hD : Continuous D) (hp : ∀ U, 0 < D U) (hW : Continuous W) (hbound : ∀ U, |W U| ≤ 1)
    (ψ : CenterConfig L →* ℝ) (hψ : ∀ s, ψ s = 1 ∨ ψ s = -1)
    (hinv : ∀ (s : Link4D L → Bool) U, D (flipConfig s U) = D U)
    (hcov : ∀ (s : CenterConfig L) U, W (flipConfig s.toAdd U) = ψ s * W U) :
    |weightedNumerator β D W / weightedPartition β (fun _ => false) D| ≤
      Ginibre.numerator faceCharacter ψ (fun _ => |β|) /
        Ginibre.partition (faceCharacter (L := L)) (fun _ => |β|) := by
  let f (U : GaugeConfig 2 L) := D U * Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) *
    W U * Ginibre.numerator faceCharacter ψ (coupling β U)
  let g (U : GaugeConfig 2 L) := D U * Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) *
    Ginibre.partition faceCharacter (coupling β U)
  let M : ℝ := Fintype.card (CenterConfig L)
  let P := Ginibre.partition faceCharacter (fun _ : Plaquette4D L => |β|)
  let Q := Ginibre.numerator faceCharacter ψ (fun _ => |β|)
  have hP : 0 < P := Ginibre.partition_pos _ _
  have hM : 0 < M := by
    unfold M
    exact_mod_cast Fintype.card_pos (α := CenterConfig L)
  have hZ := weightedPartition_pos β (fun _ => false) D hD hp
  have havgF : M * weightedNumerator β D W = ∫ U, f U ∂configHaar 2 L :=
    weightedNumerator_center_average β D W hD hW ψ hinv hcov
  have havgG : M * weightedPartition β (fun _ => false) D =
      ∫ U, g U ∂configHaar 2 L := by
    simpa [M,g,Ginibre.twist_false] using
      weightedPartition_center_average β (fun _ => false) D hD hinv
  have hf : Continuous f :=
    ((hD.mul continuous_const).mul hW).mul (continuous_centerNumerator β ψ)
  have hg : Continuous g := by
    unfold g
    apply (hD.mul continuous_const).mul
    simpa [Ginibre.twist_false] using continuous_centerPartition_coupling (L := L) β (fun _ => false)
  have hpoint (U : GaugeConfig 2 L) : |f U| * P ≤ g U*Q := by
    have h := Ginibre.numerator_ginibre faceCharacter faceCharacter_sign ψ hψ
      (coupling β U) (fun _ => |β|) (abs_coupling_le β U)
    have hh := (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg (Ginibre.numerator faceCharacter ψ (coupling β U)))
        (hbound U)) hP.le).trans h
    have hc := mul_nonneg (hp U).le (Real.exp_pos (-β * (Fintype.card (Plaquette4D L) : ℝ))).le
    simpa only [f,g,P,Q,abs_mul,abs_of_nonneg (hp U).le,abs_of_nonneg (Real.exp_pos _).le,
      mul_assoc] using mul_le_mul_of_nonneg_left hh hc
  have hint : (∫ U, |f U| * P ∂configHaar 2 L) ≤ ∫ U, g U*Q ∂configHaar 2 L :=
    integral_mono
      ((hf.abs.mul_const P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hg.mul_const Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpoint
  rw [integral_mul_const,integral_mul_const] at hint
  have hfinal := (mul_le_mul_of_nonneg_right
    (abs_integral_le_integral_abs (f := f) (μ := configHaar 2 L)) hP.le).trans hint
  rw [← havgF, ← havgG, abs_mul, abs_of_pos hM] at hfinal
  rw [abs_div,abs_of_pos hZ]
  apply (div_le_div_iff₀ hZ hP).mpr
  change |weightedNumerator β D W| * P ≤ Q * weightedPartition β (fun _ => false) D
  rw [mul_comm Q]
  exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hfinal) hM

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
