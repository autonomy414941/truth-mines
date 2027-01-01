module

public import TruthMines.Results.CancellativeDensity.Projection
public import TruthMines.Results.CancellativeDensity.Trapezoid

/-!
# A multivariate partition inequality for cancellative pairs

Induct on the coordinates where the common weight for presence
may be below one. At weight zero both families can be restricted
to sets omitting the coordinate. At weight one this coordinate
joins those already treated by the projection rule.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

variable {I : Type*} [DecidableEq I] {F G : Finset (Finset I)} {s : Finset I} {w x y : I → ℝ}

private def inside (F : Finset (Finset I)) (i : I) := F.filter fun a ↦ i ∈ a

private theorem expand {i : I} (hi : i ∈ s) (F : Finset (Finset I)) (w x : I → ℝ) :
    total s F w x = w i * total (s.erase i) (inside F i) w x +
      x i * total (s.erase i) (nonMemberSubfamily i F) w x := by
  unfold total inside nonMemberSubfamily
  rw [← sum_filter_add_sum_filter_not F (fun a ↦ i ∈ a),mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro a ha
    rw [term,← mul_prod_erase _ _ hi,ite_eq_left (mem_filter.mp ha).2]
    rfl
  · apply sum_congr rfl
    intro a ha
    rw [term,← mul_prod_erase _ _ hi,ite_eq_right (mem_filter.mp ha).2]
    rfl

private theorem unchanged (F : Finset (Finset I)) (w x : I → ℝ) (i : I) (u v : ℝ) :
    total (s.erase i) F (Function.update w i u) (Function.update x i v) =
    total (s.erase i) F w x := by
  apply sum_congr rfl
  intro a _
  apply prod_congr rfl
  exact fun j hj ↦ by simp [(mem_erase.mp hj).1]

private theorem update_nonneg (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    0 ≤ Function.update x i t j := by
  by_cases hh : j = i <;> simp [hh,ht,hx]

private theorem extend (T : Finset I) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i ∈ s, w i ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i ∈ s, w i + x i + y i = 2)
    (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset) (hd : Decodes F G) (hd' : Decodes G F)
    (hT : ∀ i ∈ s, i ∉ T → w i = 1) (ht : T ⊆ s) :
    total s F w x * total s G w y ≤ 1 := by
  induction T using Finset.induction_on generalizing s F G w x y with
  | empty =>
    have hh := fun i hi ↦ hT i hi (notMem_empty _)
    exact boundary hh hx hy hw (fun i hi ↦ by linarith only [hs i hi,hh i hi]) hf hg hd hd'
  | @insert i T hi ih =>
    have h := ht (mem_insert_self ..)
    rw [expand h,expand h G]
    apply interpolate (total_nonneg hw hx _) (total_nonneg hw hx _)
      (total_nonneg hw hy _) (total_nonneg hw hy _) (hw i) (hu i h) (hx i) (hy i) (hs i h)
    · have hFs := (slices_subset_powerset (i := i) (s := s.erase i)
          (show F ⊆ (insert i (s.erase i)).powerset by rwa [insert_erase h])).1
      have hGs := (slices_subset_powerset (i := i) (s := s.erase i)
          (show G ⊆ (insert i (s.erase i)).powerset by rwa [insert_erase h])).1
      apply ih hw (fun j hj ↦ hu j (mem_erase.mp hj).2) hx hy
        (fun j hj ↦ hs j (mem_erase.mp hj).2) hFs hGs
        (hd.nonMember i) (hd'.nonMember i)
      · exact fun j hj hn ↦ hT j (mem_erase.mp hj).2
          (by simp [(mem_erase.mp hj).1,hn])
      exact fun j hj ↦ mem_erase.mpr ⟨by rintro rfl; contradiction,ht (mem_insert_of_mem hj)⟩
    intro t ht₀ ht₁
    have hh := ih (s := s) (update_nonneg hw zero_le_one i)
      (fun j hj ↦ by by_cases h : j = i <;> simp [h,hu j hj])
      (update_nonneg hx ht₀ i) (update_nonneg hy (sub_nonneg.mpr ht₁) i)
      (fun j hj ↦ by by_cases h : j = i <;> simp [h,hs j hj]; ring)
      hf hg hd hd' (fun j hj hn ↦ by
        by_cases he : j = i
        · simp [he]
        simpa [he] using hT j hj (by simp [he,hn]))
      (fun j hj ↦ ht (mem_insert_of_mem hj))
    rw [expand h,expand h G] at hh
    simpa only [Function.update_self,unchanged,one_mul] using hh

theorem partition (hw : ∀ i, 0 ≤ w i) (hu : ∀ i ∈ s, w i ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i ∈ s, w i + x i + y i = 2)
    (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset) (hd : Decodes F G) (hd' : Decodes G F) :
    total s F w x * total s G w y ≤ 1 :=
  extend s hw hu hx hy hs hf hg hd hd' (fun _ hi hn ↦ (hn hi).elim) Subset.rfl


end TruthMines.Cancellative.Density
