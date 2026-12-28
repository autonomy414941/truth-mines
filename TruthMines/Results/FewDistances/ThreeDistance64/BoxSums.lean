module

public import TruthMines.Results.FewDistances.ThreeDistance64.AxisBoxes

/-! # Stability of finite box unions under nonnegative weighted sums -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory

private theorem pull_scale_Icc {a l u z : ℝ} (ha : 0 ≤ a) (hlu : l ≤ u)
    (hz₁ : a * l ≤ z) (hz₂ : z ≤ a * u) :
    ∃ x ∈ Icc l u, a * x = z := by
  rcases ha.eq_or_lt with rfl | hap
  · refine ⟨l, ⟨le_rfl, hlu⟩, ?_⟩
    simp only [zero_mul] at hz₁ hz₂ ⊢
    exact le_antisymm hz₁ hz₂
  · refine ⟨z / a, ⟨(le_div_iff₀ hap).2 (by rwa [mul_comm]), (div_le_iff₀ hap).2 ?_⟩, ?_⟩
    · rwa [mul_comm]
    · rw [mul_comm, div_mul_cancel₀ _ hap.ne']

private theorem weighted_Icc_scalar {a b l u m v z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlu : l ≤ u) (hmv : m ≤ v)
    (hz₁ : a * l + b * m ≤ z) (hz₂ : z ≤ a * u + b * v) :
    ∃ x ∈ Icc l u, ∃ y ∈ Icc m v, a * x + b * y = z := by
  let x' := max (a * l) (z - b * v)
  let y' := z - x'
  have hx₁ : a * l ≤ x' := le_max_left _ _
  have hx₂ : x' ≤ a * u := max_le (mul_le_mul_of_nonneg_left hlu ha) (by linarith)
  have hy₁ : b * m ≤ y' := by
    have h : x' ≤ z - b * m :=
      max_le (by linarith) (by linarith [mul_le_mul_of_nonneg_left hmv hb])
    dsimp [y']
    linarith
  have hy₂ : y' ≤ b * v := by
    have h : z - b * v ≤ x' := le_max_right _ _
    dsimp [y']
    linarith
  obtain ⟨x, hx, hxe⟩ := pull_scale_Icc ha hlu hx₁ hx₂
  obtain ⟨y, hy, hye⟩ := pull_scale_Icc hb hmv hy₁ hy₂
  exact ⟨x, hx, y, hy, by rw [hxe, hye]; dsimp [y']; ring⟩

theorem coordWeightedSum_Icc {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {l u m v : Fin n → ℝ} (hlu : l ≤ u) (hmv : m ≤ v) :
    coordWeightedSum a b (Icc l u) (Icc m v) = Icc (a • l + b • m) (a • u + b • v) := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ⟨fun j => add_le_add (mul_le_mul_of_nonneg_left (hx₁ j) ha)
        (mul_le_mul_of_nonneg_left (hy₁ j) hb),
      fun j => add_le_add (mul_le_mul_of_nonneg_left (hx₂ j) ha)
        (mul_le_mul_of_nonneg_left (hy₂ j) hb)⟩
  · rintro ⟨hz₁, hz₂⟩
    have hj (j : Fin n) := weighted_Icc_scalar ha hb (hlu j) (hmv j) (hz₁ j) (hz₂ j)
    choose x hx y hy hxy using hj
    exact ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩,
      y, ⟨fun j => (hy j).1, fun j => (hy j).2⟩, funext hxy⟩

theorem isAxisBoxUnion_empty (n : ℕ) : IsAxisBoxUnion (∅ : Set (Fin n → ℝ)) :=
  ⟨∅, by simp⟩

theorem isAxisBoxUnion_Icc {n : ℕ} (l u : Fin n → ℝ) : IsAxisBoxUnion (Icc l u) := by
  classical
  exact ⟨{(l,u)}, by simp⟩

theorem axisBoxUnion_biUnion {n : ℕ} {ι : Type*} (I : Finset ι) (F : ι → Set (Fin n → ℝ))
    (hF : ∀ i ∈ I, IsAxisBoxUnion (F i)) : IsAxisBoxUnion (⋃ i ∈ I, F i) := by
  classical
  let g (i : ι) : Finset ((Fin n → ℝ) × (Fin n → ℝ)) :=
    if h : i ∈ I then Classical.choose (hF i h) else ∅
  have hg (i : ι) (hi : i ∈ I) : F i = ⋃ j ∈ g i, Icc j.1 j.2 := by
    simp only [g, dite_eq_left hi]
    exact Classical.choose_spec (hF i hi)
  refine ⟨I.biUnion g, ?_⟩
  ext z
  simp only [mem_iUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hz⟩
    obtain ⟨j, hj, hzj⟩ := by
      simpa only [hg i hi, mem_iUnion] using hz
    exact ⟨j, ⟨i, hi, hj⟩, hzj⟩
  · rintro ⟨j, ⟨i, hi, hj⟩, hzj⟩
    exact ⟨i, hi, (hg i hi).symm ▸ mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hzj⟩⟩⟩

theorem IsAxisBoxUnion.weightedSum_closed {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : Set (Fin n → ℝ)} (hA : IsAxisBoxUnion A) (hB : IsAxisBoxUnion B) :
    IsAxisBoxUnion (coordWeightedSum a b A B) := by
  classical
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  have hset : coordWeightedSum a b (⋃ p ∈ I, Icc p.1 p.2) (⋃ q ∈ J, Icc q.1 q.2) =
      ⋃ pq ∈ I ×ˢ J, coordWeightedSum a b (Icc pq.1.1 pq.1.2) (Icc pq.2.1 pq.2.2) := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, he⟩
      simp only [mem_iUnion] at hx hy ⊢
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨q, hq, hqy⟩ := hy
      exact ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ⟨x, hpx, y, hqy, he⟩⟩
    · simp only [mem_iUnion]
      rintro ⟨⟨p,q⟩, hpq, ⟨x, hx, y, hy, he⟩⟩
      have h := Finset.mem_product.mp hpq
      exact ⟨x, mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨h.1, hx⟩⟩,
        y, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨h.2, hy⟩⟩, he⟩
  rw [hset]
  apply axisBoxUnion_biUnion
  intro pq _
  by_cases hp : pq.1.1 ≤ pq.1.2
  · by_cases hq : pq.2.1 ≤ pq.2.2
    · rw [coordWeightedSum_Icc ha hb hp hq]
      exact isAxisBoxUnion_Icc _ _
    · have he : Icc pq.2.1 pq.2.2 = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hq (h.1.trans h.2))
      rw [he]
      simpa [coordWeightedSum] using isAxisBoxUnion_empty n
  · have he : Icc pq.1.1 pq.1.2 = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hp (h.1.trans h.2))
    rw [he]
    simpa [coordWeightedSum] using isAxisBoxUnion_empty n

end TruthMines.FewDistances.ThreeDistance64
