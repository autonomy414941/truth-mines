module

public import TruthMines.Results.FewDistances.ThreeDistance64.BoxSums
public import TruthMines.Results.FewDistances.ThreeDistance64.FibreReflection

/-! # Reflection monotonicity for finite unions of coordinate boxes -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory

/-- Reflect the coordinates in the indicated finite set. -/
def flipCoords {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if j ∈ T then -z j else z j

def flipCoordinateSet {n : ℕ} (T : Finset (Fin n)) (A : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  flipCoords T '' A

theorem flipCoords_involutive {n : ℕ} (T : Finset (Fin n)) :
    Function.Involutive (flipCoords T) := by
  intro z
  funext j
  by_cases hj : j ∈ T <;> simp [flipCoords, hj]

theorem flipCoordinateSet_empty {n : ℕ} (A : Set (Fin n → ℝ)) :
    flipCoordinateSet ∅ A = A := by
  have h : flipCoords (∅ : Finset (Fin n)) = id := by
    funext z j
    simp [flipCoords]
  rw [flipCoordinateSet, h, Set.image_id]

theorem flipCoordinateSet_univ {n : ℕ} (A : Set (Fin n → ℝ)) :
    flipCoordinateSet Finset.univ A = (fun z => -z) '' A := by
  have h : flipCoords (Finset.univ : Finset (Fin n)) = fun z => -z := by
    funext z j
    simp [flipCoords, Pi.neg_apply]
  rw [flipCoordinateSet, h]

theorem flipCoordinateSet_Icc {n : ℕ} (T : Finset (Fin n)) (l u : Fin n → ℝ) :
    flipCoordinateSet T (Icc l u) =
      Icc (fun j => if j ∈ T then -u j else l j) (fun j => if j ∈ T then -l j else u j) := by
  ext z
  have he : z ∈ flipCoordinateSet T (Icc l u) ↔ flipCoords T z ∈ Icc l u := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [flipCoords_involutive T w]
    · intro hz
      exact ⟨flipCoords T z, hz, flipCoords_involutive T z⟩
  rw [he]
  simp only [mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> intro j <;> by_cases hj : j ∈ T
    · have h := hu j
      simp [flipCoords, hj] at h ⊢
      linarith
    · simpa [flipCoords, hj] using hl j
    · have h := hl j
      simp [flipCoords, hj] at h ⊢
      linarith
    · simpa [flipCoords, hj] using hu j
  · rintro ⟨hl, hu⟩
    constructor <;> intro j <;> by_cases hj : j ∈ T
    · have h := hu j
      simp [flipCoords, hj] at h ⊢
      linarith
    · simpa [flipCoords, hj] using hl j
    · have h := hl j
      simp [flipCoords, hj] at h ⊢
      linarith
    · simpa [flipCoords, hj] using hu j

theorem IsAxisBoxUnion.flip_closed {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsAxisBoxUnion A) (T : Finset (Fin n)) : IsAxisBoxUnion (flipCoordinateSet T A) := by
  obtain ⟨J, rfl⟩ := hA
  simp only [flipCoordinateSet, Set.image_iUnion]
  apply axisBoxUnion_biUnion
  intro j _
  change IsAxisBoxUnion (flipCoordinateSet T (Icc j.1 j.2))
  rw [flipCoordinateSet_Icc]
  exact isAxisBoxUnion_Icc _ _

private def baseFlip {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1)))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if i.succAbove j ∈ T then -x j else x j

private theorem baseFlip_involutive {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1))) :
    Function.Involutive (baseFlip i T) := by
  intro x
  funext j
  by_cases h : i.succAbove j ∈ T <;> simp [baseFlip, h]

private theorem baseFlip_erase {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1))) :
    baseFlip i (T.erase i) = baseFlip i T := by
  funext x j
  simp [baseFlip, Finset.mem_erase, i.succAbove_ne j]

private theorem splitAt_flip_present {n : ℕ} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∈ T) (A : Set (Fin (n + 1) → ℝ)) :
    splitAt i '' flipCoordinateSet T A =
      reflectLast '' (mapFibreBase (baseFlip i T) '' (splitAt i '' A)) := by
  simp only [flipCoordinateSet, Set.image_image]
  congr 1
  funext z
  simp [splitAt_apply, flipCoords, hi, reflectLast, mapFibreBase]
  rfl

private theorem splitAt_flip_absent {n : ℕ} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) (A : Set (Fin (n + 1) → ℝ)) :
    splitAt i '' flipCoordinateSet T A =
      mapFibreBase (baseFlip i T) '' (splitAt i '' A) := by
  simp only [flipCoordinateSet, Set.image_image]
  congr 1
  funext z
  simp [splitAt_apply, flipCoords, hi, mapFibreBase]
  rfl

theorem centerAt_flipCoordinateSet {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1)))
    (A : Set (Fin (n + 1) → ℝ)) :
    centerAt i (flipCoordinateSet T A) = flipCoordinateSet (T.erase i) (centerAt i A) := by
  apply (splitAt i).injective.image_injective
  rw [image_splitAt_centerAt, splitAt_flip_absent (Finset.notMem_erase i T),
    image_splitAt_centerAt, baseFlip_erase]
  by_cases hi : i ∈ T
  · rw [splitAt_flip_present hi, centerLast_reflectLast,
      centerLast_mapFibreBase (baseFlip_involutive i T)]
  · rw [splitAt_flip_absent hi, centerLast_mapFibreBase (baseFlip_involutive i T)]

private theorem IsAxisBoxUnion.fibre_compact {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) (i : Fin (n + 1)) (x : Fin n → ℝ) :
    IsCompact (lineFibre (splitAt i '' A) x) := by
  obtain ⟨J, rfl⟩ := hA
  rw [splitAt_image_boxFamily]
  exact lineFibre_rectUnion_isCompact _ _ _ (fun _ _ => isCompact_Icc) x

private theorem IsAxisBoxUnion.split_measurable {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) (i : Fin (n + 1)) :
    MeasurableSet (splitAt i '' A) := by
  exact (splitAt i).measurableSet_image.2 hA.isCompact.isClosed.measurableSet

theorem volume_weightedSum_centerAt_le {n : ℕ} (i : Fin (n + 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) (hB : IsAxisBoxUnion B) :
    volume (coordWeightedSum a b (centerAt i A) (centerAt i B)) ≤
      volume (coordWeightedSum a b A B) := by
  have hF := hA.weightedSum_closed ha hb hB
  have hFmeas := hF.split_measurable i
  have hFCmeas := (hF.centerAt_closed i).split_measurable i
  rw [image_splitAt_centerAt] at hFCmeas
  have hFfin (x : Fin n → ℝ) := (hF.fibre_compact i x).measure_ne_top (μ := (volume : Measure ℝ))
  rw [splitAt_image_weightedSum] at hFmeas hFCmeas hFfin
  exact volume_centerAt_weightedSum_le i a b ha hb A B (hA.fibre_compact i) (hB.fibre_compact i)
    (fun x => (hA.fibre_compact i x).measure_ne_top)
    (fun x => (hB.fibre_compact i x).measure_ne_top) hFfin hFmeas hFCmeas

/-- Center in each coordinate of an ordered list. -/
noncomputable def centerMany {n : ℕ} (I : List (Fin (n + 1)))
    (A : Set (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  I.foldl (fun B i => centerAt i B) A

theorem centerMany_flip {n : ℕ} (I : List (Fin (n + 1))) (T : Finset (Fin (n + 1)))
    (A : Set (Fin (n + 1) → ℝ)) :
    centerMany I (flipCoordinateSet T A) =
      flipCoordinateSet (I.foldl (fun J i => J.erase i) T) (centerMany I A) := by
  induction I generalizing T A with
  | nil => rfl
  | cons i I ih =>
    change centerMany I (centerAt i (flipCoordinateSet T A)) =
      flipCoordinateSet (I.foldl (fun J j => J.erase j) (T.erase i)) (centerMany I (centerAt i A))
    rw [centerAt_flipCoordinateSet, ih]

private theorem mem_fold_erase {α : Type*} [DecidableEq α] (I : List α) (T : Finset α) (i : α) :
    i ∈ I.foldl (fun J j => J.erase j) T ↔ i ∈ T ∧ i ∉ I := by
  induction I generalizing T with
  | nil => simp
  | cons j I ih => simp [ih, and_assoc, and_left_comm]

theorem volume_centerMany_eq {n : ℕ} (I : List (Fin (n + 1))) {A : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) : volume (centerMany I A) = volume A := by
  induction I generalizing A with
  | nil => rfl
  | cons i I ih =>
    change volume (centerMany I (centerAt i A)) = volume A
    exact (ih (hA.centerAt_closed i)).trans (hA.centerAt_volume_eq i)

theorem volume_centerMany_weighted_le {n : ℕ} (I : List (Fin (n + 1))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set (Fin (n + 1) → ℝ)}
    (hA : IsAxisBoxUnion A) (hB : IsAxisBoxUnion B) :
    volume (coordWeightedSum a b (centerMany I A) (centerMany I B)) ≤
      volume (coordWeightedSum a b A B) := by
  induction I generalizing A B with
  | nil => exact le_rfl
  | cons i I ih =>
    change volume (coordWeightedSum a b (centerMany I (centerAt i A))
      (centerMany I (centerAt i B))) ≤ volume (coordWeightedSum a b A B)
    exact (ih (hA.centerAt_closed i) (hB.centerAt_closed i)).trans
      (volume_weightedSum_centerAt_le i ha hb hA hB)

/-- Exact reflected-volume monotonicity for a finite union of boxes. -/
theorem volume_weighted_neg_ge {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {A : Set (Fin (n + 1) → ℝ)} (hA : IsAxisBoxUnion A) :
    volume A ≤ volume (coordWeightedSum a b A ((fun z => -z) '' A)) := by
  let I := (Finset.univ : Finset (Fin (n + 1))).toList
  let B := flipCoordinateSet Finset.univ A
  have hT : I.foldl (fun J j => J.erase j) (Finset.univ : Finset (Fin (n + 1))) = ∅ := by
    ext j
    simp [mem_fold_erase, I]
  have hsame : centerMany I B = centerMany I A := by
    change centerMany I (flipCoordinateSet Finset.univ A) = centerMany I A
    rw [centerMany_flip, hT, flipCoordinateSet_empty]
  have hsub : centerMany I A ⊆ coordWeightedSum a b (centerMany I A) (centerMany I B) := by
    intro z hz
    refine ⟨z, hz, z, hsame.symm ▸ hz, ?_⟩
    rw [← add_smul, hab, one_smul]
  rw [← flipCoordinateSet_univ]
  exact (volume_centerMany_eq I hA).symm.le.trans
    ((measure_mono hsub).trans (volume_centerMany_weighted_le I ha hb hA (hA.flip_closed _)))

end TruthMines.FewDistances.ThreeDistance64
