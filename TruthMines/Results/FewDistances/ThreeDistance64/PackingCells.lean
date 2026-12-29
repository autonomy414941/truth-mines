module

public import TruthMines.Results.FewDistances.ThreeDistance64.BoxBuffer

/-! # Finite separated cells for signed coordinate-box packing -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {n : ℕ}
local notation "P" => (Fin (n + 1) → ℝ)

theorem IsAxisBoxUnion.translate_closed {A : Set P} (hA : IsAxisBoxUnion A) (z : P) :
    IsAxisBoxUnion ((z + ·) '' A) := by
  have he : (z + ·) '' A = coordWeightedSum 1 1 (Icc z z) A := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨z, ⟨le_rfl, le_rfl⟩, y, hy, by simp⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      simp only [Icc_self, mem_singleton_iff] at hx
      subst x
      exact ⟨y, hy, by simp⟩
  rw [he]
  exact (isAxisBoxUnion_Icc z z).weightedSum_closed (by norm_num) (by norm_num) hA

theorem IsAxisBoxUnion.smul_closed {A : Set P} (hA : IsAxisBoxUnion A) {s : ℝ}
    (hs : 0 ≤ s) : IsAxisBoxUnion (s • A) := by
  have he : s • A = coordWeightedSum s 0 A (Icc 0 0) := by
    ext w
    simp [coordWeightedSum, mem_smul_set]
  rw [he]
  exact hA.weightedSum_closed hs (by norm_num) (isAxisBoxUnion_Icc 0 0)

/-- Copies of a box buffer around a finite collection of centres. -/
def boxCopies (H : Finset P) (s : ℝ) (Q : Set P) : Set P :=
  ⋃ z ∈ H, (z + ·) '' (s • Q)

theorem boxCopies_axisBoxUnion (H : Finset P) {s : ℝ} (hs : 0 ≤ s) {Q : Set P}
    (hQ : IsAxisBoxUnion Q) : IsAxisBoxUnion (boxCopies H s Q) :=
  axisBoxUnion_biUnion _ _ (fun z _ => (hQ.smul_closed hs).translate_closed z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem mem_pulledBall_iff {e : P ≃L[ℝ] E} {r : ℝ} {z : P} :
    z ∈ pulledBall e r ↔ ‖e z‖ ≤ r := by
  simp [pulledBall, Metric.mem_closedBall, dist_zero_right]

theorem translate_scaled_near {e : P ≃L[ℝ] E} {Q : Set P} {s R : ℝ}
    (hs : 0 ≤ s) (hQ : Q ⊆ pulledBall e R) {c z : P}
    (hz : z ∈ (c + ·) '' (s • Q)) : ‖e (z - c)‖ ≤ s * R := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨p, hp, he⟩ := mem_smul_set.mp hw
  have hpR := mem_pulledBall_iff.mp (hQ hp)
  rw [← he, show c + s • p - c = s • p by abel, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left hpR hs

theorem boxCopies_near {e : P ≃L[ℝ] E} {Q : Set P} {s R : ℝ}
    (hs : 0 ≤ s) (hQ : Q ⊆ pulledBall e R) {H : Finset P} {z : P}
    (hz : z ∈ boxCopies H s Q) : ∃ c ∈ H, ‖e (z - c)‖ ≤ s * R := by
  simp only [boxCopies, mem_iUnion] at hz
  obtain ⟨c,hc,hz⟩ := hz
  exact ⟨c,hc,translate_scaled_near hs hQ hz⟩

/-- Two clouds of radius less than one half around distinct separated
families of centres cannot meet. -/
theorem disjoint_of_near_separated {e : P ≃L[ℝ] E} {R : ℝ} (hR : 2 * R < 1)
    {A B C D : Set P}
    (hA : ∀ z ∈ A, ∃ x ∈ C, ‖e (z - x)‖ ≤ R)
    (hB : ∀ z ∈ B, ∃ y ∈ D, ‖e (z - y)‖ ≤ R)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 1 ≤ ‖e (x - y)‖) : Disjoint A B := by
  refine Set.disjoint_left.mpr (fun z hz hz' => ?_)
  obtain ⟨x,hx,hxz⟩ := hA z hz
  obtain ⟨y,hy,hyz⟩ := hB z hz'
  have hmin := hsep x hx y hy
  have hmax : ‖e (x - y)‖ ≤ 2 * R := by
    rw [show x - y = (z - y) - (z - x) by abel, map_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith

theorem volume_boxCopies_eq {e : P ≃L[ℝ] E} {Q : Set P} {s R : ℝ}
    (hs : 0 ≤ s) (hQbox : IsAxisBoxUnion Q) (hQ : Q ⊆ pulledBall e R)
    (hrad : 2 * (s * R) < 1) (H : Finset P)
    (hsep : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → 1 ≤ ‖e (x - y)‖) :
    volume (boxCopies H s Q) = (H.card : ℝ≥0∞) * (ENNReal.ofReal (s ^ (n + 1)) * volume Q) := by
  have hd : (↑H : Set P).PairwiseDisjoint (fun c => (c + ·) '' (s • Q)) := by
    intro x hx y hy hxy
    exact disjoint_of_near_separated hrad
      (C := {x}) (D := {y})
      (fun z hz => ⟨x, rfl, translate_scaled_near hs hQ hz⟩)
      (fun z hz => ⟨y, rfl, translate_scaled_near hs hQ hz⟩)
      (by
        intro a ha b hb
        rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
        exact hsep x hx y hy hxy)
  rw [boxCopies, measure_biUnion_finset hd
    (fun x _ => ((hQbox.smul_closed hs).translate_closed x).isCompact.isClosed.measurableSet)]
  simp [volume_coord_smul hs, nsmul_eq_mul]

/-- Displaced signed centres used by the exact packing comparison. -/
def signedCloud (tau : P) (a b : ℝ) (A : Set P) : Set P :=
  (tau + ·) '' coordWeightedSum a b A ((fun x => -x) '' A)

theorem signedCloud_axisBoxUnion {tau : P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : Set P} (hA : IsAxisBoxUnion A) : IsAxisBoxUnion (signedCloud tau a b A) := by
  rw [signedCloud, ← flipCoordinateSet_univ]
  exact (hA.weightedSum_closed ha hb (hA.flip_closed _)).translate_closed tau

theorem volume_signedCloud_ge {tau : P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {A : Set P} (hA : IsAxisBoxUnion A) : volume A ≤ volume (signedCloud tau a b A) := by
  rw [signedCloud, volume_coord_translate]
  exact volume_weighted_neg_ge ha hb hab hA

theorem signedCloud_boxCopies_near {e : P ≃L[ℝ] E} {Q : Set P} {s R a b : ℝ}
    (hs : 0 ≤ s) (hQ : Q ⊆ pulledBall e R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {tau z : P} {H : Finset P}
    (hz : z ∈ signedCloud tau a b (boxCopies H s Q)) :
    ∃ p ∈ signedCloud tau a b (↑H : Set P), ‖e (z - p)‖ ≤ s * R := by
  obtain ⟨w, ⟨x, hx, y, ⟨y', hy, rfl⟩, rfl⟩, rfl⟩ := hz
  obtain ⟨x₀,hi,hx₀⟩ := boxCopies_near hs hQ hx
  obtain ⟨y₀,hj,hy₀⟩ := boxCopies_near hs hQ hy
  refine ⟨tau + (a • x₀ + b • (-y₀)), ⟨_, ⟨x₀, hi, -y₀, ⟨y₀, hj, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rw [show (tau + (a • x + b • (-y'))) - (tau + (a • x₀ + b • (-y₀))) =
      a • (x - x₀) - b • (y' - y₀) by module, map_sub, map_smul, map_smul]
  calc
    _ ≤ ‖a • e (x - x₀)‖ + ‖b • e (y' - y₀)‖ := norm_sub_le _ _
    _ = a * ‖e (x - x₀)‖ + b * ‖e (y' - y₀)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (s * R) + b * (s * R) :=
      add_le_add (mul_le_mul_of_nonneg_left hx₀ ha) (mul_le_mul_of_nonneg_left hy₀ hb)
    _ = s * R := by rw [← add_mul, hab, one_mul]

end TruthMines.FewDistances.ThreeDistance64
