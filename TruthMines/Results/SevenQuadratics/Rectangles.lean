module

public import TruthMines.Results.SevenQuadratics.Differences
public import TruthMines.Results.SevenQuadratics.Residues

/-! A coordinate cutoff, including the constant coordinate used for linear terms. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

lemma box_pos {X : ℕ} {p : Pts ℤ} (hp : p ∈ box (interval X)) : 0 ≤ p := by
  obtain ⟨hx,hy,hz⟩ := mem_box.mp hp
  have h {x : ℤ} (hx : x ∈ interval X) : 0 ≤ x := by have := mem_Icc.mp hx; omega
  exact ⟨fun i ↦ h (hx i),h hy,h hz⟩

structure Coordinate (u : Pts ℤ → ℤ) : Prop where
  mem : ∀ {X : ℕ} {p}, p ∈ box (interval X) → u p ∈ interval X
  cut : ∀ X, ∃ T : ℕ → Pts ℤ, ∀ p ∈ box (interval X), ∀ a : ℕ,
    (a:ℤ)+1 ≤ u p ↔ T a ≤ p

lemma coordinate_x (i : I) : Coordinate (fun p ↦ p.1 i) := by
  refine ⟨fun hp ↦ (mem_box.mp hp).1 i, fun X ↦ ?_⟩
  refine ⟨fun a ↦ (Pi.single i (a+1),0,0), fun p hp a ↦ ?_⟩
  constructor
  · intro h
    refine ⟨?_,(box_pos hp).2⟩
    intro j
    by_cases hj : j = i
    · simpa [hj] using h
    simpa [hj] using (show 0 ≤ p.1 j from (box_pos hp).1 j)
  · intro h
    simpa using h.1 i

lemma coordinate_y : Coordinate (fun p ↦ p.2.1) :=
  ⟨fun hp ↦ (mem_box.mp hp).2.1, fun _ ↦
    ⟨fun a ↦ (0,a+1,0), fun _ hp _ ↦
      ⟨fun h ↦ ⟨(box_pos hp).1,h,(box_pos hp).2.2⟩,fun h ↦ h.2.1⟩⟩⟩

lemma coordinate_z : Coordinate (fun p ↦ p.2.2) :=
  ⟨fun hp ↦ (mem_box.mp hp).2.2, fun _ ↦
    ⟨fun a ↦ (0,0,a+1), fun _ hp _ ↦
      ⟨fun h ↦ ⟨(box_pos hp).1,(box_pos hp).2.1,h⟩,fun h ↦ h.2.2⟩⟩⟩

lemma coordinate_one : Coordinate (fun _ ↦ 1) := by
  constructor
  · intro X p hp
    have := mem_Icc.mp (mem_box.mp hp).2.2
    exact mem_Icc.mpr ⟨le_rfl,by omega⟩
  · intro X
    refine ⟨fun a ↦ if a = 0 then 0 else (0,0,(X:ℤ)+1),?_⟩
    intro p hp a
    have := mem_Icc.mp (mem_box.mp hp).2.2
    dsimp only
    split_ifs with ha
    · simp [ha,box_pos hp]
    exact iff_of_false (by omega) (fun h ↦ by have : (X:ℤ)+1 ≤ p.2.2 := h.2.2; omega)

variable {X J : ℕ} {u v : Pts ℤ → ℤ} {α : Type} {S : Finset α}
  {W : α → Pts ℤ → ℂ} {χ : α → AddChar ℤ ℂ} {B : ℝ}

def RectBound (S : Finset α) (X : ℕ) (W : α → Pts ℤ → ℂ) (B : ℝ) :=
  ∀ t, ∑ k ∈ S, ‖rect X t (W k)‖ ≤ B

lemma RectBound.nonneg (h : RectBound S X W B) : 0 ≤ B :=
  (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (h 0)

lemma rect_mixed (hu : Coordinate u) (hv : Coordinate v) (c : ℤ) (t : Pts ℤ) (X : ℕ) :
    ∃ T : ℕ → ℕ → Pts ℤ, ∀ (χ : AddChar ℤ ℂ) (W : Pts ℤ → ℂ),
      rect X t (fun p ↦ W p * χ (c*u p*v p)) =
        rect X t W + ∑ a ∈ range X, ∑ b ∈ range X, mixed χ c a b * rect X (T a b) W := by
  obtain ⟨U,hU⟩ := hu.cut X
  obtain ⟨V,hV⟩ := hv.cut X
  refine ⟨fun a b ↦ (t ⊔ (U a ⊔ V b)), ?_⟩
  intro χ W
  simp only [rect,sum_filter,mul_sum]
  have hs {ι κ ρ : Type} (A : Finset ι) (B : Finset κ) (C : Finset ρ) (f : ι → κ → ρ → ℂ) :
      ∑ a ∈ A, ∑ b ∈ B, ∑ p ∈ C, f a b p = ∑ p ∈ C, ∑ a ∈ A, ∑ b ∈ B, f a b p := by
    simp_rw [sum_comm (s := B) (t := C)]
    rw [sum_comm]
  rw [hs, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [sup_le_iff, ← hU p hp, ← hV p hp]
  by_cases ht : t ≤ p
  · rw [telescope_two χ c (hu.mem hp) (hv.mem hp), mul_add,mul_one]
    simp only [ht,ite_true,true_and,sum_mul,ite_mul,zero_mul,mul_ite,mul_zero,mul_comm (W p)]
  simp [ht]

lemma RectBound.mixed_phase (h : RectBound S X W B) (hX : 0 < X)
    (hu : Coordinate u) (hv : Coordinate v) (c : ℤ)
    (hc : ∀ k ∈ S, Slow (χ k) X J) :
    RectBound S X (fun k p ↦ W k p * χ k (c*u p*v p))
      ((1+diffCost c) * ((J:ℝ)+1)^2 * B) := by
  intro t
  obtain ⟨T,hT⟩ := rect_mixed hu hv c t X
  let D := diffCost c * ((J:ℝ)+1)^2 / (X:ℝ)^2
  have hd : 0 ≤ D := div_nonneg
    (mul_nonneg (diffCost_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hB := h.nonneg
  calc
    _ ≤ ∑ k ∈ S, (‖rect X t (W k)‖ +
        ∑ a ∈ range X, ∑ b ∈ range X, D * ‖rect X (T a b) (W k)‖) := by
      apply sum_le_sum
      intro k hk
      rw [hT]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
      apply sum_le_sum
      intro a ha
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (mixed_bound (hc k hk) c ha hb) (norm_nonneg _)
    _ ≤ B + ∑ _a ∈ range X, ∑ _b ∈ range X, D * B := by
      rw [sum_add_distrib, sum_comm (s := S) (t := range X)]
      apply add_le_add (h t)
      apply sum_le_sum
      intro a _
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h _) hd
    _ = B + diffCost c * ((J:ℝ)+1)^2 * B := by
      simp only [sum_const,card_range,nsmul_eq_mul,D]
      have : (X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
      field_simp
    _ ≤ _ := by
      rw [add_mul,one_mul,add_mul]
      exact add_le_add (le_mul_of_one_le_left hB (one_le_pow₀ (by simp))) le_rfl

end TruthMines.Results.SevenQuadratics
