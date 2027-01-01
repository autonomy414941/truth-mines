/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.PeriodicAxialHaar

/-!
# Exact product integral and axial plaquette elimination

The selected plaquettes are pairwise distinct actual plaquettes. Their
joint holonomy law is independent Haar, by the triangular coordinate change.
Discarding the other factors is valid for nonnegative weights bounded by one.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (hL : ∀ i, 2 ≤ L i)

theorem integral_selected_product (w : G → ℝ) :
    (∫ U, ∏ e : sweptLinks L, w (plaquetteHolonomyG U (sweepPlaquette L hL e))
      ∂configHaarG G L) =
      (∫ g, w g ∂groupHaar G) ^ (3 * Fintype.card (Site4D L) - 3) := by
  classical
  obtain ⟨H,hHol,_,hmp⟩ := exists_plaquetteHomeomorph (G := G) L hL
  let f (U : Link4D L → G) := ∏ e : sweptLinks L, w (U e.val)
  have hf (U : Link4D L → G) :
      (∏ e : sweptLinks L, w (plaquetteHolonomyG U (sweepPlaquette L hL e))) = f (H U) := by
    unfold f
    exact Fintype.prod_congr _ _ fun e => congrArg w (hHol U e).symm
  simp_rw [hf]
  rw [hmp.integral_comp H.toMeasurableEquiv.measurableEmbedding f]
  have hf' (U : Link4D L → G) :
      f U = ∏ e : Link4D L, (if e ∈ sweptLinks L then w (U e) else 1) := by
    unfold f
    calc
      _ = ∏ e ∈ sweptLinks L, w (U e) :=
        prod_coe_sort (s := sweptLinks L) (f := fun e => w (U e))
      _ = _ := (prod_ite_mem_eq (sweptLinks L) (fun e => w (U e))).symm
  simp_rw [hf']
  unfold configHaarG
  rw [integral_fintype_prod_eq_prod (fun e g => if e ∈ sweptLinks L then w g else 1)]
  have hfactor (e : Link4D L) :
      (∫ g, (if e ∈ sweptLinks L then w g else 1) ∂groupHaar G) =
        if e ∈ sweptLinks L then (∫ g,w g ∂groupHaar G) else 1 := by
    by_cases he : e ∈ sweptLinks L <;> simp [he]
  simp_rw [hfactor]
  rw [prod_ite_mem_eq, prod_const, card_sweptLinks L]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [∀ i, NeZero (L i)] in
theorem continuous_plaquetteHolonomy (p : Plaquette4D L) :
    Continuous (fun U : Link4D L → G => plaquetteHolonomyG U p) := by
  unfold plaquetteHolonomyG
  fun_prop

include hL in
/-- Upper bound for the actual all-plaquette product, with the exact
four-dimensional selected count. -/
theorem integral_plaquette_product_le (w : G → ℝ) (hw : Continuous w)
    (h0 : ∀ g, 0 ≤ w g) (h1 : ∀ g, w g ≤ 1) :
    (∫ U, ∏ p : Plaquette4D L, w (plaquetteHolonomyG U p) ∂configHaarG G L) ≤
      (∫ g,w g ∂groupHaar G) ^ (3 * Fintype.card (Site4D L) - 3) := by
  classical
  rw [← integral_selected_product L hL w]
  have hc (p : Plaquette4D L) :=
    hw.comp (continuous_plaquetteHolonomy (G := G) L p)
  have hleft : Continuous (fun U : Link4D L → G =>
      ∏ p : Plaquette4D L, w (plaquetteHolonomyG U p)) :=
    continuous_finsetProd _ fun p _ => hc p
  have hright : Continuous (fun U : Link4D L → G =>
      ∏ e : sweptLinks L, w (plaquetteHolonomyG U (sweepPlaquette L hL e))) :=
    continuous_finsetProd _ fun e _ => hc (sweepPlaquette L hL e)
  apply integral_mono
    (hleft.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hright.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro U
  let Q : Finset (Plaquette4D L) := univ.image (sweepPlaquette L hL)
  calc
    _ ≤ ∏ p ∈ Q, w (plaquetteHolonomyG U p) :=
      prod_le_prod_of_subset_of_le_one₀ (subset_univ Q) (fun p _ => h0 _) (fun p _ _ => h1 _)
    _ = _ := prod_image (fun x _ y _ h => sweepPlaquette_injective L hL h)

end TruthMines.Results.YangMills4DMassGap.AxialSweep
