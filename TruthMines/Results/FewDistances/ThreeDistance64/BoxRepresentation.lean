module

public import TruthMines.Results.FewDistances.ThreeDistance64.BoxFibre
public import Mathlib.Data.Finset.Powerset

/-! # Finite rectangular representations of centered fibres -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory
open scoped ENNReal

/-- A finite union of rectangles whose second coordinate is a line slice. -/
def rectUnion {X ι : Type*} (I : Finset ι) (B : ι → Set X) (F : ι → Set ℝ) :
    Set (X × ℝ) :=
  ⋃ i ∈ I, B i ×ˢ F i

theorem lineFibre_rectUnion {X ι : Type*} (I : Finset ι) (B : ι → Set X) (F : ι → Set ℝ)
    (x : X) [∀ i, Decidable (x ∈ B i)] :
    lineFibre (rectUnion I B F) x = ⋃ i ∈ I.filter (fun k => x ∈ B k), F i := by
  ext y
  simp only [lineFibre, rectUnion, mem_preimage, mem_iUnion, mem_prod, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, hx, hy⟩
    exact ⟨i, ⟨hi, hx⟩, hy⟩
  · rintro ⟨i, ⟨hi, hx⟩, hy⟩
    exact ⟨i, hi, hx, hy⟩

theorem centeredFibre_isCompact (F : Set ℝ) : IsCompact (centeredFibre F) := by
  classical
  by_cases hF : F.Nonempty
  · rw [centeredFibre, ite_eq_left hF]
    exact isCompact_Icc
  · simp [centeredFibre, hF]

theorem lineFibre_rectUnion_isCompact {X ι : Type*} (I : Finset ι) (B : ι → Set X)
    (F : ι → Set ℝ) (hF : ∀ i ∈ I, IsCompact (F i)) (x : X) :
    IsCompact (lineFibre (rectUnion I B F) x) := by
  classical
  rw [lineFibre_rectUnion]
  exact (I.filter (fun k => x ∈ B k)).isCompact_biUnion
    (fun i hi => hF i (Finset.mem_filter.mp hi).1)

theorem lineFibre_rectUnion_measure_ne_top {X ι : Type*} (I : Finset ι) (B : ι → Set X)
    (F : ι → Set ℝ) (hF : ∀ i ∈ I, IsCompact (F i)) (x : X) :
    volume (lineFibre (rectUnion I B F) x) ≠ ∞ :=
  (lineFibre_rectUnion_isCompact I B F hF x).measure_ne_top

theorem centerLast_rectUnion {X ι : Type*} (I : Finset ι) (B : ι → Set X)
    (F : ι → Set ℝ) (hfin : ∀ x, volume (lineFibre (rectUnion I B F) x) ≠ ∞) :
    centerLast (rectUnion I B F) =
      ⋃ J ∈ I.powerset, (⋂ i ∈ J, B i) ×ˢ centeredFibre (⋃ i ∈ J, F i) := by
  classical
  ext z
  change (z.2 ∈ centeredFibre (lineFibre (rectUnion I B F) z.1)) ↔ _
  simp only [mem_iUnion, mem_prod, mem_iInter]
  constructor
  · intro hz
    let J := I.filter (fun k => z.1 ∈ B k)
    have hJ : J ∈ I.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [lineFibre_rectUnion] at hz
    exact ⟨J, hJ, (fun i hi => (Finset.mem_filter.mp hi).2), hz⟩
  · rintro ⟨J, hJ, hB, hFy⟩
    have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
    have hsub : (⋃ i ∈ J, F i) ⊆ lineFibre (rectUnion I B F) z.1 := by
      intro y hy
      rw [lineFibre_rectUnion]
      simp only [mem_iUnion, Finset.mem_filter] at hy ⊢
      obtain ⟨i, hi, hyi⟩ := hy
      exact ⟨i, ⟨hJI hi, hB i hi⟩, hyi⟩
    exact centeredFibre_mono hsub (hfin z.1) hFy

theorem centerLast_rectUnion_measurable {X ι : Type*} [MeasurableSpace X]
    (I : Finset ι) (B : ι → Set X) (F : ι → Set ℝ)
    (hB : ∀ i ∈ I, MeasurableSet (B i))
    (hfin : ∀ x, volume (lineFibre (rectUnion I B F) x) ≠ ∞) :
    MeasurableSet (centerLast (rectUnion I B F)) := by
  classical
  rw [centerLast_rectUnion I B F hfin]
  apply MeasurableSet.biUnion (Finset.countable_toSet _)
  intro J hJ
  exact (MeasurableSet.biInter (Finset.countable_toSet J)
    (fun i hi => hB i (Finset.mem_powerset.mp hJ hi))).prod
    (centeredFibre_isCompact _).isClosed.measurableSet

end TruthMines.FewDistances.ThreeDistance64
