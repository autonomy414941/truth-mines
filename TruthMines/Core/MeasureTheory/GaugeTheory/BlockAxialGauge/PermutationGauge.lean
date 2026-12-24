/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.ContourPermutations
public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.BasedSmallField
public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.OrbitCoordinates

/-!
# The Bałaban coordinate-permutation contour gauge

Every non-root site is assigned a based block center and signed displacement.
The contour family consists of all permutations of its nonzero coordinate
runs, each executed consecutively in the indicated sign. Curvature controls
the common chart by actual adjacent swaps, including reverse directions.
The uniform weights give the classical contour mean; site-dependent weights
on this same native family are allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open _root_.MeasureTheory Set LogMean Function

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The family omits zero-length runs, so equal weighting does not repeat
a contour because of arbitrary permutations of missing directions. -/
abbrev ActiveAxis (d : Fin 4 → AxisRun) := {i : Fin 4 // (d i).length ≠ 0}

abbrev AxisOrder (d : Fin 4 → AxisRun) := Equiv.Perm (ActiveAxis d)

noncomputable def contourOrder (d : Fin 4 → AxisRun) (σ : AxisOrder d) : List (Fin 4) :=
  (Finset.univ : Finset (ActiveAxis d)).toList.map (fun i => (σ i).val)

theorem contourOrder_nodup (d : Fin 4 → AxisRun) (σ : AxisOrder d) :
    (contourOrder d σ).Nodup :=
  (Finset.nodup_toList _).map (Subtype.val_injective.comp σ.injective)

theorem mem_contourOrder (d : Fin 4 → AxisRun) (σ : AxisOrder d) (i : Fin 4) :
    i ∈ contourOrder d σ ↔ (d i).length ≠ 0 := by
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact (σ j).2
  · intro h
    have hm : σ.symm ⟨i, h⟩ ∈ (Finset.univ : Finset (ActiveAxis d)).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    exact List.mem_map.mpr ⟨_, hm, congrArg Subtype.val (σ.apply_symm_apply ⟨i, h⟩)⟩

theorem contourOrder_perm (d : Fin 4 → AxisRun) (σ τ : AxisOrder d) :
    (contourOrder d σ).Perm (contourOrder d τ) :=
  (List.perm_ext_iff_of_nodup (contourOrder_nodup d σ) (contourOrder_nodup d τ)).mpr
    (fun i => (mem_contourOrder d σ i).trans (mem_contourOrder d τ i).symm)

theorem contourOrder_length_le (d : Fin 4 → AxisRun) (σ : AxisOrder d) :
    (contourOrder d σ).length ≤ 4 := by
  have h := Fintype.card_le_of_injective (f := fun i : ActiveAxis d => i.val) Subtype.val_injective
  simpa only [contourOrder, List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_fin] using h

/-- Actual block-centered signed runs, with a numerical curvature budget.
A classical centered block supplies its own root and signed displacements.
The finite calculation works even for assignments with periodic winding. -/
structure BlockContourData (T : Finset (Link4D L)) (ρ ε : ℝ) where
  center : BasedSite T → Site4D L
  center_root : ∀ x, ¬ (incomingForestLinks T (center x)).Nonempty
  runs : BasedSite T → Fin 4 → AxisRun
  reaches : ∀ x, contourEnd (runs x) (center x)
    (contourOrder (runs x) (Equiv.refl _)) = x.val
  rectangleRadius : ℝ
  radius_nonneg : 0 ≤ rectangleRadius
  radius_small : rectangleRadius ≤ 1/128
  six_rectangles : (6 : ℝ) * rectangleRadius ≤ ρ/2
  rectangle_area : ∀ x (i j : Fin 4),
    (((runs x i).length * (runs x j).length : ℕ) : ℝ) * ε ≤ rectangleRadius/2

/-- Site-dependent weights on the actual active-axis order type. -/
structure BlockContourWeights {T : Finset (Link4D L)} {ρ ε : ℝ}
    (D : BlockContourData T ρ ε) where
  value : (x : BasedSite T) → AxisOrder (D.runs x) → ℝ
  nonnegative : ∀ x σ, 0 ≤ value x σ
  sum_one : ∀ x, ∑ σ, value x σ = 1

noncomputable def BlockContourWeights.uniform {T : Finset (Link4D L)} {ρ ε : ℝ}
    (D : BlockContourData T ρ ε) : BlockContourWeights D where
  value x _ := (Fintype.card (AxisOrder (D.runs x)) : ℝ)⁻¹
  nonnegative x σ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one x := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card (AxisOrder (D.runs x)) ≠ 0 :=
      ne_of_gt (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc)

noncomputable def blockContour {T : Finset (Link4D L)} {ρ ε : ℝ} (D : BlockContourData T ρ ε)
    (U : SmallField N L ε) (x : BasedSite T) (σ : AxisOrder (D.runs x)) : SUN N :=
  contourHolonomy U.1 (D.runs x) (D.center x) (contourOrder (D.runs x) σ)

noncomputable def blockContourCenter {T : Finset (Link4D L)} {ρ ε : ℝ}
    (D : BlockContourData T ρ ε) (U : SmallField N L ε) (x : BasedSite T) : SUN N :=
  blockContour D U x (Equiv.refl _)

theorem blockContour_within {T : Finset (Link4D L)} {ρ ε : ℝ} (D : BlockContourData T ρ ε)
    (hρ : 0 ≤ ρ) (hρs : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (U : SmallField N L ε) (x : BasedSite T) (σ : AxisOrder (D.runs x)) :
    sunLogWithin ρ (blockContourCenter D U x) (blockContour D U x σ) :=
  contourHolonomy_within_of_perm U.1 (D.runs x) D.radius_nonneg D.radius_small hε hεs
    U.2 (D.rectangle_area x) hρ hρs D.six_rectangles (D.center x)
    (contourOrder_perm _ _ _) (contourOrder_length_le _ _)

theorem blockContour_basedAction {T : Finset (Link4D L)} {ρ ε : ℝ} (D : BlockContourData T ρ ε)
    (g : BasedGauge N T) (U : SmallField N L ε) (x : BasedSite T) (σ : AxisOrder (D.runs x)) :
    blockContour D (g • U) x σ = blockContour D U x σ * (g x)⁻¹ := by
  have he := (contourEnd_perm (D.runs x) (D.center x)
    (contourOrder_perm (D.runs x) σ (Equiv.refl _))).trans (D.reaches x)
  unfold blockContour
  change contourHolonomy (gaugeTransform (extendBased g) U.1) _ _ _ = _
  rw [contourHolonomy_gaugeTransform, he, extendBased_root g _ (D.center_root x),
    one_mul, extendBased_apply]

section Mean

variable [NeZero N] {T : Finset (Link4D L)} {ρ ε : ℝ} (D : BlockContourData T ρ ε)
variable (hρ : 0 ≤ ρ) (hρs : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
variable (W : BlockContourWeights D)

noncomputable def blockRelativeContour (U : SmallField N L ε) (x : BasedSite T)
    (σ : AxisOrder (D.runs x)) : SUN N :=
  (blockContourCenter D U x)⁻¹ * blockContour D U x σ

include hρ hρs hε hεs in
omit [NeZero N] in
theorem blockRelativeContour_within (U : SmallField N L ε) (x : BasedSite T)
    (σ : AxisOrder (D.runs x)) :
    sunLogWithin ρ 1 (blockRelativeContour D U x σ) := by
  simpa only [mul_one, inv_mul_cancel, blockRelativeContour] using
    sunLogWithin_mul_mul (blockContourCenter D U x)⁻¹ 1
      (blockContour_within D hρ hρs hε hεs U x σ)

noncomputable def blockAveragedCoordinate (U : SmallField N L ε) : BasedGauge N T :=
  fun x => blockContourCenter D U x *
    sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) 1
      (blockRelativeContour D U x) (blockRelativeContour_within D hρ hρs hε hεs U x)

private theorem sameContourMean (x : BasedSite T) (C C' : SUN N)
    (P P' : AxisOrder (D.runs x) → SUN N)
    (hp : ∀ σ, sunLogWithin ρ C (P σ)) (hp' : ∀ σ, sunLogWithin ρ C' (P' σ))
    (hc : C = C') (he : P = P') :
    sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) C P hp =
      sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) C' P' hp' := by
  subst C'
  subst P'
  rfl

/-- The constructed native coordinate is literally the mean of the entire
coordinate-permutation contour family with the requested site weights. -/
theorem blockAveragedCoordinate_eq_contourMean (U : SmallField N L ε) (x : BasedSite T) :
    blockAveragedCoordinate D hρ hρs hε hεs W U x =
      sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x)
        (blockContourCenter D U x) (blockContour D U x)
        (blockContour_within D hρ hρs hε hεs U x) := by
  let C := blockContourCenter D U x
  let u := blockRelativeContour D U x
  let M := sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) 1 u
    (blockRelativeContour_within D hρ hρs hε hεs U x)
  have h := sunLogMean_mul_mul hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) 1 u
    (blockRelativeContour_within D hρ hρs hε hεs U x) C 1
  change C * M = _
  refine (mul_one (C * M)).symm.trans (h.trans ?_)
  apply sameContourMean D hρ hρs W x _ _ _ _ _ _
  · exact (mul_one (C * 1)).trans (mul_one C)
  · funext σ
    simp only [u, blockRelativeContour, mul_one, C, ← mul_assoc, mul_inv_cancel, one_mul]

theorem blockAveragedCoordinate_basedAction (g : BasedGauge N T) (U : SmallField N L ε) :
    blockAveragedCoordinate D hρ hρs hε hεs W (g • U) =
      blockAveragedCoordinate D hρ hρs hε hεs W U * g⁻¹ := by
  funext x
  rw [Pi.mul_apply, Pi.inv_apply, blockAveragedCoordinate_eq_contourMean,
    blockAveragedCoordinate_eq_contourMean]
  let C := blockContourCenter D U x
  let u := blockContour D U x
  let t := (g x)⁻¹
  have h := sunLogMean_mul_mul hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) C u
    (blockContour_within D hρ hρs hε hεs U x) 1 t
  have ht : (1 : SUN N) * t = t := one_mul t
  apply Eq.trans _ (h.symm.trans _)
  · apply sameContourMean D hρ hρs W x _ _ _ _ _ _
    · rw [one_mul]
      exact blockContour_basedAction D g U x (Equiv.refl _)
    · funext σ
      rw [one_mul]
      exact blockContour_basedAction D g U x σ
  · simp only [one_mul, t, C, u]

theorem continuous_blockAveragedCoordinate :
    Continuous (blockAveragedCoordinate (N := N) D hρ hρs hε hεs W) := by
  refine continuous_pi fun x => ?_
  have hc (σ : AxisOrder (D.runs x)) : Continuous (fun U : SmallField N L ε => blockContour D U x σ) :=
    (continuous_contourHolonomy (D.runs x) (D.center x) (contourOrder (D.runs x) σ)).comp
      continuous_subtype_val
  have hC : Continuous (fun U : SmallField N L ε => blockContourCenter D U x) := hc (Equiv.refl _)
  have hu : Continuous (fun U : SmallField N L ε => blockRelativeContour D U x) :=
    continuous_pi fun σ => hC.inv.mul (hc σ)
  let C := {v : AxisOrder (D.runs x) → SUN N // ∀ j, sunLogWithin ρ 1 (v j)}
  let f (U : SmallField N L ε) : C :=
    ⟨blockRelativeContour D U x, blockRelativeContour_within D hρ hρs hε hεs U x⟩
  let m (v : C) : SUN N := sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) 1 v.1 v.2
  have hm : Continuous m := continuous_sunLogMean hρ hρs (W.value x) (W.nonnegative x) (W.sum_one x) 1
  have hf : Continuous f := hu.subtype_mk _
  have hmf : Continuous (m ∘ f) := hm.comp hf
  exact hC.mul hmf

end Mean

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
