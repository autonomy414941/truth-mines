module

public import TruthMines.Results.FewDistances.ThreeDistance64.BoxRepresentation
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Coordinate permutations in the finite-box packing argument -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory

/-- Put the distinguished coordinate after all the remaining coordinates. -/
def splitAt {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans MeasurableEquiv.prodComm

@[simp] theorem splitAt_apply {n : ℕ} (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    splitAt i z = ((fun j => z (i.succAbove j)), z i) := rfl

theorem splitAt_measurePreserving {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (splitAt i) volume
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) :=
  Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)

theorem volume_splitAt_image {n : ℕ} (i : Fin (n + 1)) (A : Set (Fin (n + 1) → ℝ)) :
    ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) (splitAt i '' A) = volume A := by
  rw [← (splitAt_measurePreserving i).map_eq, (splitAt i).map_apply,
    Set.preimage_image_eq _ (splitAt i).injective]

/-- Center fibres parallel to a specified coordinate. -/
noncomputable def centerAt {n : ℕ} (i : Fin (n + 1)) (A : Set (Fin (n + 1) → ℝ)) :
    Set (Fin (n + 1) → ℝ) :=
  splitAt i ⁻¹' centerLast (splitAt i '' A)

theorem image_splitAt_centerAt {n : ℕ} (i : Fin (n + 1)) (A : Set (Fin (n + 1) → ℝ)) :
    splitAt i '' centerAt i A = centerLast (splitAt i '' A) :=
  Set.image_preimage_eq _ (splitAt i).surjective

theorem volume_centerAt {n : ℕ} (i : Fin (n + 1)) (A : Set (Fin (n + 1) → ℝ))
    (hA : MeasurableSet (splitAt i '' A))
    (hCA : MeasurableSet (centerLast (splitAt i '' A)))
    (hfin : ∀ x, volume (lineFibre (splitAt i '' A) x) ≠ ⊤) :
    volume (centerAt i A) = volume A := by
  rw [← volume_splitAt_image i (centerAt i A), image_splitAt_centerAt,
    prod_measure_centerLast _ hA hCA hfin, volume_splitAt_image]

theorem splitAt_image_Icc {n : ℕ} (i : Fin (n + 1)) (l u : Fin (n + 1) → ℝ) :
    splitAt i '' Icc l u =
      Icc (fun j => l (i.succAbove j)) (fun j => u (i.succAbove j)) ×ˢ Icc (l i) (u i) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨fun j => hx.1 (i.succAbove j), fun j => hx.2 (i.succAbove j)⟩, ⟨hx.1 i, hx.2 i⟩⟩
  · rintro ⟨hz, hi⟩
    let x := (splitAt i).symm z
    have hzx : splitAt i x = z := (splitAt i).apply_symm_apply z
    have hxi : x i = z.2 := congrArg Prod.snd hzx
    have hxj (j : Fin n) : x (i.succAbove j) = z.1 j := congrFun (congrArg Prod.fst hzx) j
    refine ⟨x, ⟨?_, ?_⟩, hzx⟩
    · exact i.forall_iff_succAbove.2
        ⟨by rw [hxi]; exact hi.1, fun j => by rw [hxj j]; exact hz.1 j⟩
    · exact i.forall_iff_succAbove.2
        ⟨by rw [hxi]; exact hi.2, fun j => by rw [hxj j]; exact hz.2 j⟩

/-- Weighted addition of sets in a real vector space. -/
def coordWeightedSum {E : Type*} [Add E] [SMul ℝ E]
    (a b : ℝ) (A B : Set E) : Set E :=
  {z | ∃ x ∈ A, ∃ y ∈ B, a • x + b • y = z}

theorem splitAt_image_weightedSum {n : ℕ} (i : Fin (n + 1)) (a b : ℝ)
    (A B : Set (Fin (n + 1) → ℝ)) :
    splitAt i '' coordWeightedSum a b A B =
      sliceWeightedSum a b (splitAt i '' A) (splitAt i '' B) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨splitAt i x, mem_image_of_mem _ hx, splitAt i y, mem_image_of_mem _ hy, rfl, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hl, hr⟩
    exact ⟨a • x + b • y, ⟨x, hx, y, hy, rfl⟩, Prod.ext hl hr⟩

theorem volume_centerAt_weightedSum_le {n : ℕ} (i : Fin (n + 1)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (A B : Set (Fin (n + 1) → ℝ))
    (hAc : ∀ x, IsCompact (lineFibre (splitAt i '' A) x))
    (hBc : ∀ x, IsCompact (lineFibre (splitAt i '' B) x))
    (hAf : ∀ x, volume (lineFibre (splitAt i '' A) x) ≠ ⊤)
    (hBf : ∀ x, volume (lineFibre (splitAt i '' B) x) ≠ ⊤)
    (hCf : ∀ x, volume
      (lineFibre (sliceWeightedSum a b (splitAt i '' A) (splitAt i '' B)) x) ≠ ⊤)
    (hC : MeasurableSet (sliceWeightedSum a b (splitAt i '' A) (splitAt i '' B)))
    (hCC : MeasurableSet (centerLast (sliceWeightedSum a b (splitAt i '' A) (splitAt i '' B)))) :
    volume (coordWeightedSum a b (centerAt i A) (centerAt i B)) ≤
      volume (coordWeightedSum a b A B) := by
  rw [← volume_splitAt_image i (coordWeightedSum a b (centerAt i A) (centerAt i B)),
    ← volume_splitAt_image i (coordWeightedSum a b A B), splitAt_image_weightedSum,
    splitAt_image_weightedSum, image_splitAt_centerAt, image_splitAt_centerAt]
  exact sliceWeightedSum_center_measure_le _ ha hb hAc hBc hAf hBf hCf hC hCC

end TruthMines.FewDistances.ThreeDistance64
