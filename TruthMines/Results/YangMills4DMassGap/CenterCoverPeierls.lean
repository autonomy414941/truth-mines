/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverMonopoleCost
public import TruthMines.Results.YangMills4DMassGap.CenterCoverDressedMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # All-cube action floor and conditional chessboard--Peierls estimate

Each positively oriented face in the chosen orientation appears exactly
twice in the translated cube boundaries. The normalized probability bound
retains the actual partition denominator. Applying a chessboard estimate
requires the genuine measurable site/bond reflection-compatible monopole
events; this module does not assert that construction.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes plaquette plaquetteEquiv shiftEquiv)
open MeasureTheory Set
open scoped BigOperators Classical

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The true sum over translated cube faces counts the selected three
face orientations exactly twice. This remains true for short tori. -/
theorem cubeFaces_sum (E : Plaquette4D L → ℝ) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    (∑ x : Site4D L, ∑ a : Fin 6, E (cubeFaces x hij hjk a)) =
      2 * ((∑ x : Site4D L, E (cubeFace x i j hij)) +
        (∑ x : Site4D L, E (cubeFace x i k (hij.trans hjk))) +
        (∑ x : Site4D L, E (cubeFace x j k hjk))) := by
  have h1 : (∑ x : Site4D L, E (cubeFace (shiftSite x j) i k (hij.trans hjk))) =
      ∑ x : Site4D L, E (cubeFace x i k (hij.trans hjk)) := by
    simpa only [TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.shiftEquiv_apply] using
      (shiftEquiv j).sum_comp (fun x : Site4D L => E (cubeFace x i k (hij.trans hjk)))
  have h2 : (∑ x : Site4D L, E (cubeFace (shiftSite x k) i j hij)) =
      ∑ x : Site4D L, E (cubeFace x i j hij) := by
    simpa only [TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.shiftEquiv_apply] using
      (shiftEquiv k).sum_comp (fun x : Site4D L => E (cubeFace x i j hij))
  have h3 : (∑ x : Site4D L, E (cubeFace (shiftSite x i) j k hjk)) =
      ∑ x : Site4D L, E (cubeFace x j k hjk) := by
    simpa only [TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.shiftEquiv_apply] using
      (shiftEquiv i).sum_comp (fun x : Site4D L => E (cubeFace x j k hjk))
  simp_rw [Fin.sum_univ_succ,cubeFaces]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
  simp_rw [Finset.sum_add_distrib,h1,h2,h3]
  simp
  ring

/-- If every cube of one orientation has six-face action at least κ,
the total actual plaquette action is at least κ|V|/2. -/
theorem all_cube_orientation_action_floor (E : Plaquette4D L → ℝ) (hE : ∀ p, 0 ≤ E p)
    {κ : ℝ} {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hcost : ∀ x, κ ≤ ∑ a : Fin 6, E (cubeFaces x hij hjk a)) :
    (Fintype.card (Site4D L) : ℝ) * κ / 2 ≤ ∑ p : Plaquette4D L, E p := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hcost x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cubeFaces_sum] at h
  let ij : PlaneAxes := ⟨(i,j),hij⟩
  let ik : PlaneAxes := ⟨(i,k),hij.trans hjk⟩
  let jk : PlaneAxes := ⟨(j,k),hjk⟩
  have h1 : ij ≠ ik := fun he => hjk.ne (congrArg (fun q : PlaneAxes => q.1.2) he)
  have h2 : ij ≠ jk := fun he => hij.ne (congrArg (fun q : PlaneAxes => q.1.1) he)
  have h3 : ik ≠ jk := fun he => hij.ne (congrArg (fun q : PlaneAxes => q.1.1) he)
  let F : PlaneAxes → ℝ := fun p => ∑ x : Site4D L, E (plaquette x p)
  have hF : ∀ p, 0 ≤ F p := fun p => Finset.sum_nonneg (fun _ _ => hE _)
  have hs : (∑ p ∈ ({ij,ik,jk} : Finset PlaneAxes), F p) ≤ ∑ p, F p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hF p)
  have hsum : (∑ p : Plaquette4D L, E p) = ∑ p : PlaneAxes, F p := by
    rw [← (plaquetteEquiv (L:=L)).symm.sum_comp E,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  rw [hsum]
  rw [Finset.sum_insert (by simp [h1,h2]),Finset.sum_insert (by simp [h3]),Finset.sum_singleton] at hs
  change (∑ x : Site4D L, E (cubeFace x i j hij)) +
    ((∑ x : Site4D L, E (cubeFace x i k (hij.trans hjk))) +
      ∑ x : Site4D L, E (cubeFace x j k hjk)) ≤ _ at hs
  linarith

variable {A : Type*} [AddCommGroup A] {H : Type} [Group H] [PseudoMetricSpace H]

/-- The deterministic numerator floor for the actual central cube charges,
with the local action-distance cost explicit. -/
theorem all_monopole_action_floor
    (hleft : ∀ g a b : H, dist (g*a) (g*b) = dist a b)
    (hright : ∀ g a b : H, dist (a*g) (b*g) = dist a b)
    (z : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * z (Multiplicative.ofAdd a) = z (Multiplicative.ofAdd a) * g)
    {D κ : ℝ} (hD : ∀ a : A, a ≠ 0 → D ≤ dist 1 (z (Multiplicative.ofAdd a)))
    (U : Link4D L → H) (σ : Plaquette4D L → A) (E : Plaquette4D L → ℝ)
    (hE : ∀ p, 0 ≤ E p)
    (hcost : ∀ p, D/6 ≤ dist 1 (centralAct z (-σ p) (plaquetteHolonomyG U p)) → κ ≤ E p)
    {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hm : ∀ x, cubeCharge σ x i j k ≠ 0) :
    (Fintype.card (Site4D L) : ℝ)*κ/2 ≤ ∑ p : Plaquette4D L, E p :=
  all_cube_orientation_action_floor E hE hij hjk (fun x =>
    monopole_cube_action_floor hleft hright z hc hD U σ E hE hcost x hij hjk (hm x))

section Probability

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)

omit [SecondCountableTopology G] in
/-- Actual normalized Wilson probability of any measurable all-cube event
with the established action floor. The denominator is the original Z. -/
theorem wilson_orientation_event_bound (β : ℝ) (κ : ℝ)
    (hZ : 0 < partitionFunctionG ρ L β)
    (E : Set (Link4D L → G)) (hE : MeasurableSet E)
    (hcost : ∀ U ∈ E, β * ((Fintype.card (Site4D L) : ℝ) * κ / 2) ≤ wilsonActionG ρ β U) :
    (wilsonMeasureG ρ L β).real E ≤
      Real.exp (-β*((Fintype.card (Site4D L) : ℝ) * κ / 2)) / partitionFunctionG ρ L β := by
  let C := Real.exp (-β*((Fintype.card (Site4D L) : ℝ)*κ/2)) / partitionFunctionG ρ L β
  have hC : 0 ≤ C := by dsimp [C]; positivity
  unfold Measure.real wilsonMeasureG
  rw [withDensity_apply _ hE]
  have hp : ∀ᵐ U ∂(configHaarG G L).restrict E,
      ENNReal.ofReal (Real.exp (-wilsonActionG ρ β U) / partitionFunctionG ρ L β) ≤ ENNReal.ofReal C :=
    (ae_restrict_iff' hE).2 (ae_of_all _ fun U hU =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (by have h := neg_le_neg (hcost U hU); simpa only [neg_mul] using h)) hZ.le))
  have h := lintegral_mono_ae hp
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  have hm : configHaarG G L E ≤ 1 := prob_le_one
  have hmul : ENNReal.ofReal C * configHaarG G L E ≤ ENNReal.ofReal C := by
    calc _ ≤ ENNReal.ofReal C * 1 := by gcongr
         _ = _ := mul_one _
  have hh := h.trans hmul
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hC)

end Probability

end TruthMines.Results.YangMills4DMassGap.CenterCover
