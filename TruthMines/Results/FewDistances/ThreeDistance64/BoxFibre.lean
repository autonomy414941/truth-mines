module

public import TruthMines.Results.FewDistances.ThreeDistance64.LinePacking
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Fibre centering for the signed packing bound

Replacing a fibre by its centered interval preserves its content. The
one-dimensional endpoint comparison controls weighted sums after centering.
-/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory
open scoped ENNReal

/-- A nonempty fibre is centered to the closed interval of the same length.
The convention for an empty fibre preserves projection support. -/
noncomputable def centeredFibre (F : Set ℝ) : Set ℝ := by
  classical
  exact if F.Nonempty then Icc (-(volume F).toReal / 2) ((volume F).toReal / 2) else ∅

theorem volume_centeredFibre {F : Set ℝ} (hfinite : volume F ≠ ∞) :
    volume (centeredFibre F) = volume F := by
  classical
  by_cases hF : F.Nonempty
  · rw [centeredFibre, ite_eq_left hF, Real.volume_Icc]
    rw [show (volume F).toReal / 2 - (-(volume F).toReal / 2) = (volume F).toReal
      by ring, ENNReal.ofReal_toReal hfinite]
  · have he : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    simp [centeredFibre, he]

theorem centeredFibre_mono {F G : Set ℝ} (hsub : F ⊆ G) (hfinite : volume G ≠ ∞) :
    centeredFibre F ⊆ centeredFibre G := by
  classical
  by_cases hF : F.Nonempty
  · have hG := hF.mono hsub
    have hm := ENNReal.toReal_mono hfinite (measure_mono hsub :
      volume F ≤ volume G)
    simp only [centeredFibre, ite_eq_left hF, ite_eq_left hG]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  · simp [centeredFibre, hF]

/-- The final-coordinate fibre of a product-space set. -/
def lineFibre {X : Type*} (A : Set (X × ℝ)) (x : X) : Set ℝ :=
  Prod.mk x ⁻¹' A

/-- Center all fibres in the last coordinate, keeping their base points. -/
noncomputable def centerLast {X : Type*} (A : Set (X × ℝ)) : Set (X × ℝ) :=
  {z | z.2 ∈ centeredFibre (lineFibre A z.1)}

theorem prod_measure_centerLast {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A : Set (X × ℝ)}
    (hA : MeasurableSet A) (hCA : MeasurableSet (centerLast A))
    (hfin : ∀ x, volume (lineFibre A x) ≠ ∞) :
    μ.prod volume (centerLast A) = μ.prod volume A := by
  rw [Measure.prod_apply hCA, Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  change volume (centeredFibre (lineFibre A x)) = volume (lineFibre A x)
  exact volume_centeredFibre (hfin x)

/-- Weighted sums in a product, tracking the distinguished coordinate. -/
def sliceWeightedSum {X : Type*} [Add X] [SMul ℝ X]
    (a b : ℝ) (A B : Set (X × ℝ)) : Set (X × ℝ) :=
  {z | ∃ u ∈ A, ∃ v ∈ B,
    a • u.1 + b • v.1 = z.1 ∧ a * u.2 + b * v.2 = z.2}

/-- Centering a pair of sets cannot yield a larger fibre than centering
their original weighted sum. -/
theorem sliceWeightedSum_center_subset {X : Type*} [Add X] [SMul ℝ X]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set (X × ℝ)}
    (hAc : ∀ x, IsCompact (lineFibre A x)) (hBc : ∀ x, IsCompact (lineFibre B x))
    (hAf : ∀ x, volume (lineFibre A x) ≠ ∞) (hBf : ∀ x, volume (lineFibre B x) ≠ ∞)
    (hCf : ∀ x, volume (lineFibre (sliceWeightedSum a b A B) x) ≠ ∞) :
    sliceWeightedSum a b (centerLast A) (centerLast B) ⊆
      centerLast (sliceWeightedSum a b A B) := by
  classical
  intro z hz
  obtain ⟨u, hu, v, hv, hzu, hzv⟩ := hz
  let F := lineFibre A u.1
  let G := lineFibre B v.1
  let C := lineFibre (sliceWeightedSum a b A B) z.1
  change u.2 ∈ centeredFibre F at hu
  change v.2 ∈ centeredFibre G at hv
  change z.2 ∈ centeredFibre C
  have hFn : F.Nonempty := by
    by_contra hn
    simp [centeredFibre, hn] at hu
  have hGn : G.Nonempty := by
    by_contra hn
    simp [centeredFibre, hn] at hv
  have hsub : lineWeightedSum a b F G ⊆ C := by
    rintro y ⟨s, hs, t, ht, he⟩
    exact ⟨(u.1, s), hs, (v.1, t), ht, hzu, he⟩
  have hCn : C.Nonempty := by
    obtain ⟨s, hs⟩ := hFn
    obtain ⟨t, ht⟩ := hGn
    exact ⟨a * s + b * t, hsub ⟨s, hs, t, ht, rfl⟩⟩
  have hm := (line_weighted_volume_lower ha hb (hAc u.1) (hBc v.1)
    hFn hGn).trans (measure_mono hsub)
  have hC0 : volume C ≠ ∞ := hCf _
  have hFF : ENNReal.ofReal a * volume F ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAf _)
  have hGF : ENNReal.ofReal b * volume G ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBf _)
  have hmr := ENNReal.toReal_mono hC0 hm
  rw [ENNReal.toReal_add hFF hGF, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hmr
  simp only [centeredFibre, ite_eq_left hFn, ite_eq_left hGn, ite_eq_left hCn, mem_Icc] at hu hv ⊢
  have hlow := add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
  have hhigh := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
  exact ⟨by linarith only [hlow, hmr, hzv], by linarith only [hhigh, hmr, hzv]⟩

theorem sliceWeightedSum_center_measure_le {X : Type*}
    [Add X] [SMul ℝ X] [MeasurableSpace X] (μ : Measure X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set (X × ℝ)}
    (hAc : ∀ x, IsCompact (lineFibre A x)) (hBc : ∀ x, IsCompact (lineFibre B x))
    (hAf : ∀ x, volume (lineFibre A x) ≠ ∞) (hBf : ∀ x, volume (lineFibre B x) ≠ ∞)
    (hCf : ∀ x, volume (lineFibre (sliceWeightedSum a b A B) x) ≠ ∞)
    (hC : MeasurableSet (sliceWeightedSum a b A B))
    (hCC : MeasurableSet (centerLast (sliceWeightedSum a b A B))) :
    μ.prod volume (sliceWeightedSum a b (centerLast A) (centerLast B)) ≤
      μ.prod volume (sliceWeightedSum a b A B) := by
  exact (measure_mono (sliceWeightedSum_center_subset ha hb hAc hBc hAf hBf hCf)).trans_eq
    (prod_measure_centerLast μ hC hCC hCf)

end TruthMines.FewDistances.ThreeDistance64
