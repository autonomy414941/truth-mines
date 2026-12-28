module

public import TruthMines.Results.FewDistances.ThreeDistance64.CoordinatePacking
public import Mathlib.Data.Finset.Max

/-! # Finite axis-box unions are closed under coordinate centering -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory

/-- A finite union of coordinatewise closed boxes. Empty boxes are allowed. -/
def IsAxisBoxUnion {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∃ I : Finset ((Fin n → ℝ) × (Fin n → ℝ)), A = ⋃ p ∈ I, Icc p.1 p.2

theorem axisBoxUnion_biUnion_Icc {n : ℕ} {ι : Type*}
    (I : Finset ι) (F : ι → Set (Fin n → ℝ))
    (hF : ∀ i ∈ I, ∃ l u, F i = Icc l u) :
    IsAxisBoxUnion (⋃ i ∈ I, F i) := by
  classical
  let g (i : ι) : (Fin n → ℝ) × (Fin n → ℝ) :=
    if hi : i ∈ I then
      (Classical.choose (hF i hi), Classical.choose (Classical.choose_spec (hF i hi)))
    else (0, 0)
  have hg (i : ι) (hi : i ∈ I) : F i = Icc (g i).1 (g i).2 := by
    simp only [g, dite_eq_left hi]
    exact Classical.choose_spec (Classical.choose_spec (hF i hi))
  refine ⟨I.image g, ?_⟩
  ext z
  simp only [mem_iUnion, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hz⟩
    exact ⟨g i, ⟨i, hi, rfl⟩, hg i hi ▸ hz⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hz⟩
    exact ⟨i, hi, (hg i hi).symm ▸ hz⟩

theorem IsAxisBoxUnion.isCompact {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAxisBoxUnion A) :
    IsCompact A := by
  obtain ⟨I, rfl⟩ := hA
  exact I.isCompact_biUnion (fun _ _ => isCompact_Icc)

theorem inter_Icc_eq_Icc {n : ℕ} {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (L U : ι → Fin n → ℝ) :
    ∃ l u : Fin n → ℝ, (⋂ i ∈ J, Icc (L i) (U i)) = Icc l u := by
  classical
  let l (j : Fin n) := (J.image (fun i => L i j)).max' (hJ.image _)
  let u (j : Fin n) := (J.image (fun i => U i j)).min' (hJ.image _)
  refine ⟨l, u, ?_⟩
  ext z
  simp only [mem_iInter, mem_Icc]
  constructor
  · intro hz
    refine ⟨fun j => ?_, fun j => ?_⟩
    · apply Finset.max'_le
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (hz i hi).1 j
    · apply Finset.le_min'
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (hz i hi).2 j
  · intro hz i hi
    refine ⟨fun j => ?_, fun j => ?_⟩
    · exact (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k => L k j) hi)).trans (hz.1 j)
    · exact (hz.2 j).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem (fun k => U k j) hi))

theorem splitAt_image_boxFamily {n : ℕ} (i : Fin (n + 1))
    (J : Finset ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) :
    splitAt i '' (⋃ p ∈ J, Icc p.1 p.2) =
      rectUnion J
        (fun p => Icc (fun j => p.1 (i.succAbove j)) (fun j => p.2 (i.succAbove j)))
        (fun p => Icc (p.1 i) (p.2 i)) := by
  simp only [rectUnion, Set.image_iUnion, splitAt_image_Icc]

theorem splitAt_preimage_Icc_prod {n : ℕ} (i : Fin (n + 1))
    (l u : Fin n → ℝ) (a b : ℝ) :
    splitAt i ⁻¹' (Icc l u ×ˢ Icc a b) =
      Icc ((splitAt i).symm (l, a)) ((splitAt i).symm (u, b)) := by
  let low := (splitAt i).symm (l, a)
  let high := (splitAt i).symm (u, b)
  have hl : splitAt i low = (l, a) := (splitAt i).apply_symm_apply _
  have hh : splitAt i high = (u, b) := (splitAt i).apply_symm_apply _
  have himage : splitAt i '' Icc low high = Icc l u ×ˢ Icc a b := by
    rw [splitAt_image_Icc]
    have hl₁ : (fun j => low (i.succAbove j)) = l := congrArg Prod.fst hl
    have hh₁ : (fun j => high (i.succAbove j)) = u := congrArg Prod.fst hh
    have hl₂ : low i = a := congrArg Prod.snd hl
    have hh₂ : high i = b := congrArg Prod.snd hh
    rw [hl₁, hh₁, hl₂, hh₂]
  rw [← himage, Set.preimage_image_eq _ (splitAt i).injective]

private theorem empty_coordinate_box {n : ℕ} :
    (∅ : Set (Fin (n + 1) → ℝ)) = Icc (fun _ => 1) (fun _ => 0) := by
  ext z
  simp only [mem_empty_iff_false, mem_Icc, false_iff]
  intro hz
  linarith [hz.1 0, hz.2 0]

theorem IsAxisBoxUnion.centerAt_closed {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) (i : Fin (n + 1)) : IsAxisBoxUnion (centerAt i A) := by
  classical
  obtain ⟨J, rfl⟩ := hA
  let L (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := fun j : Fin n => p.1 (i.succAbove j)
  let U (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := fun j : Fin n => p.2 (i.succAbove j)
  let F (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := Icc (p.1 i) (p.2 i)
  have hm := lineFibre_rectUnion_measure_ne_top J (fun p => Icc (L p) (U p)) F
    (fun _ _ => isCompact_Icc)
  unfold centerAt
  rw [splitAt_image_boxFamily, centerLast_rectUnion _ _ _ hm]
  simp only [preimage_iUnion]
  apply axisBoxUnion_biUnion_Icc
  intro K _
  by_cases hK : K.Nonempty
  · obtain ⟨l, u, he⟩ := inter_Icc_eq_Icc K hK L U
    rw [he]
    by_cases hU : (⋃ p ∈ K, F p).Nonempty
    · rw [centeredFibre, ite_eq_left hU, splitAt_preimage_Icc_prod]
      exact ⟨_, _, rfl⟩
    · refine ⟨fun _ => 1, fun _ => 0, ?_⟩
      rw [← empty_coordinate_box]
      simp [centeredFibre, hU]
  · have hK' := Finset.not_nonempty_iff_eq_empty.mp hK
    subst K
    refine ⟨fun _ => 1, fun _ => 0, ?_⟩
    rw [← empty_coordinate_box]
    simp [centeredFibre]

theorem IsAxisBoxUnion.centerAt_volume_eq {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) (i : Fin (n + 1)) : volume (centerAt i A) = volume A := by
  obtain ⟨J, rfl⟩ := hA
  apply volume_centerAt
  · rw [splitAt_image_boxFamily]
    exact (J.isCompact_biUnion (fun _ _ => isCompact_Icc.prod isCompact_Icc)).isClosed.measurableSet
  · rw [splitAt_image_boxFamily]
    apply centerLast_rectUnion_measurable
    · exact fun _ _ => measurableSet_Icc
    · exact lineFibre_rectUnion_measure_ne_top _ _ _ (fun _ _ => isCompact_Icc)
  · rw [splitAt_image_boxFamily]
    exact lineFibre_rectUnion_measure_ne_top _ _ _ (fun _ _ => isCompact_Icc)

end TruthMines.FewDistances.ThreeDistance64
