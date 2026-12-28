module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxRiemannGrid

/-!
# Surface-size error between corner sums
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open Filter MeasureTheory Set
open scoped BigOperators

/-- Fixing one frequency leaves exactly one of the m_i coordinate fibres. -/
theorem card_boxGridFace_mul {m : Fin 4 → ℕ} (i : Fin 4) (v : Fin (m i)) :
    (Finset.univ.filter (fun k : BoxSite m => k i = v)).card * m i =
      Fintype.card (BoxSite m) := by
  classical
  let U := {k : BoxSite m // k i = v}
  let e : U × Fin (m i) ≃ BoxSite m :=
    { toFun := fun x => Function.update x.1.1 i x.2
      invFun := fun x => (⟨Function.update x i v, by simp⟩, x i)
      left_inv := by
        rintro ⟨⟨x, hx⟩, y⟩
        apply Prod.ext
        · apply Subtype.ext
          funext j
          by_cases h : j = i
          · subst j
            simpa using hx.symm
          · simp [Function.update_of_ne h]
        · simp
      right_inv := by
        intro x
        funext j
        by_cases h : j = i
        · subst j
          simp
        · simp [Function.update_of_ne h] }
  have he := Fintype.card_congr e
  simpa [U, Fintype.card_prod, Fintype.card_subtype] using he

theorem card_boxGridFace_real {m : Fin 4 → ℕ} (i : Fin 4) (v : Fin (m i)) :
    ((Finset.univ.filter (fun k : BoxSite m => k i = v)).card : ℝ) =
      (Fintype.card (BoxSite m) : ℝ) / (m i : ℝ) := by
  have hM : (0 : ℝ) < m i := by exact_mod_cast (Nat.zero_le v.val).trans_lt v.isLt
  exact (eq_div_iff hM.ne').2 (by exact_mod_cast card_boxGridFace_mul i v)

theorem card_boxGridFaces_bound {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (v : BoxSite m) :
    ((Finset.univ.filter (fun k : BoxSite m => ∃ i, k i = v i)).card : ℝ) ≤
      4 * (Fintype.card (BoxSite m) : ℝ) / (n : ℝ) := by
  classical
  let A (i : Fin 4) := Finset.univ.filter (fun k : BoxSite m => k i = v i)
  let B := Finset.univ.filter (fun k : BoxSite m => ∃ i, k i = v i)
  have hB : B = Finset.univ.biUnion A := by
    ext k
    simp [B, A]
  have hBcard : B.card ≤ ∑ i, (A i).card := by
    rw [hB]
    exact Finset.card_biUnion_le
  calc
    _ ≤ (∑ i : Fin 4, ((A i).card : ℝ)) := by exact_mod_cast hBcard
    _ ≤ ∑ _i : Fin 4, (Fintype.card (BoxSite m) : ℝ) / (n : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (card_boxGridFace_real i (v i)).le.trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hn) (by exact_mod_cast hm i))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem boxGridInterior_corner_sum {m : Fin 4 → ℕ} (f : (Fin 4 → ℝ) → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : BoxSite m => ∀ i, (k i).val + 1 < m i),
        f (boxGridHigh k)) =
      ∑ k ∈ Finset.univ.filter (fun k : BoxSite m => ∀ i, 0 < (k i).val), f (boxGridLow k) := by
  classical
  let A := Finset.univ.filter (fun k : BoxSite m => ∀ i, (k i).val + 1 < m i)
  let B := Finset.univ.filter (fun k : BoxSite m => ∀ i, 0 < (k i).val)
  let U (k : BoxSite m) (hk : k ∈ A) : BoxSite m := fun i => ⟨(k i).val + 1, (Finset.mem_filter.mp hk).2 i⟩
  change (∑ k ∈ A, f (boxGridHigh k)) = ∑ k ∈ B, f (boxGridLow k)
  refine Finset.sum_bij U ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Nat.zero_lt_succ _⟩
  · intro k hk l hl h
    funext i
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg (fun x : BoxSite m => (x i).val) h)
  · intro k hk
    have hpos := (Finset.mem_filter.mp hk).2
    let l : BoxSite m := fun i => ⟨(k i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (k i).isLt⟩
    have hl : l ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      (Nat.sub_add_cancel (hpos i)).symm ▸ (k i).isLt⟩
    exact ⟨l, hl, funext fun i => Fin.ext (Nat.sub_add_cancel (hpos i))⟩
  · intro k hk
    apply congrArg f
    funext i
    simp [boxGridLow, boxGridHigh, U]

/-- The corner sums differ by at most a surface-sized fraction of the range:
the interior corners are identical after shifting every frequency by one. -/
theorem boxGridCornerGap {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (f : (Fin 4 → ℝ) → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Set.Icc (0 : Fin 4 → ℝ) 1, a ≤ f x ∧ f x ≤ b) :
    (∑ k : BoxSite m, f (boxGridHigh k)) - (∑ k : BoxSite m, f (boxGridLow k)) ≤
      (4 * (Fintype.card (BoxSite m) : ℝ) / (n : ℝ)) * (b - a) := by
  classical
  have hm₀ (i : Fin 4) : 0 < m i := hn.trans_le (hm i)
  let A := Finset.univ.filter (fun k : BoxSite m => ∀ i, (k i).val + 1 < m i)
  let B := Finset.univ.filter (fun k : BoxSite m => ∀ i, 0 < (k i).val)
  let C := Finset.univ.filter (fun k : BoxSite m => ¬∀ i, (k i).val + 1 < m i)
  let v : BoxSite m := fun i => ⟨m i - 1, by have := hm₀ i; omega⟩
  let g (x : Fin 4 → ℝ) := f x - a
  have hCsub : C ⊆ Finset.univ.filter (fun k : BoxSite m => ∃ i, k i = v i) := by
    intro k hk
    have hi : ∃ i, ¬(k i).val + 1 < m i := not_forall.mp (Finset.mem_filter.mp hk).2
    obtain ⟨i, hi⟩ := hi
    have hv : (k i).val = m i - 1 := by have := (k i).isLt; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext hv⟩
  have hC : (C.card : ℝ) ≤ 4 * (Fintype.card (BoxSite m) : ℝ) / (n : ℝ) :=
    by
      have hle : (C.card : ℝ) ≤
          ((Finset.univ.filter (fun k : BoxSite m => ∃ i, k i = v i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hCsub
      exact hle.trans (card_boxGridFaces_bound hn hm v)
  have hL (k : BoxSite m) : 0 ≤ g (boxGridLow k) :=
    sub_nonneg.mpr (hF _ (boxGridLow_mem hm₀ k)).1
  have hH (k : BoxSite m) : g (boxGridHigh k) ≤ b - a :=
    sub_le_sub_right (hF _ (boxGridHigh_mem hm₀ k)).2 _
  have h₁ : (∑ k : BoxSite m, g (boxGridHigh k)) ≤
      (∑ k ∈ B, g (boxGridLow k)) + (C.card : ℝ) * (b - a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun k : BoxSite m => ∀ i, (k i).val + 1 < m i) (fun k => g (boxGridHigh k))]
    change (∑ k ∈ A, g (boxGridHigh k)) + (∑ k ∈ C, g (boxGridHigh k)) ≤ _
    rw [boxGridInterior_corner_sum g]
    change (∑ k ∈ B, g (boxGridLow k)) + (∑ k ∈ C, g (boxGridHigh k)) ≤ _
    apply add_le_add_right
    calc
      _ ≤ ∑ _k ∈ C, (b - a) := Finset.sum_le_sum fun k _ => hH k
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have h₂ : (∑ k ∈ B, g (boxGridLow k)) ≤ ∑ k : BoxSite m, g (boxGridLow k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hL k
  have h₃ := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hab)
  dsimp only [g] at h₁ h₂
  simp only [Finset.sum_sub_distrib] at h₁ h₂
  linarith only [h₁, h₂, h₃]

/-- Uniform lower-corner integral error from only the oscillation on the cube. -/
theorem boxGridIntegral_sub_lower {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (f : (Fin 4 → ℝ) → ℝ) (hf : Continuous f) (hmono : MonotoneOn f (Set.Icc 0 1))
    {a b : ℝ} (hab : a ≤ b) (hF : ∀ x ∈ Set.Icc (0 : Fin 4 → ℝ) 1, a ≤ f x ∧ f x ≤ b) :
    0 ≤ (∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, f x) -
      (∑ k : BoxSite m, f (boxGridLow k)) / (Fintype.card (BoxSite m) : ℝ) ∧
    (∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, f x) -
      (∑ k : BoxSite m, f (boxGridLow k)) / (Fintype.card (BoxSite m) : ℝ) ≤ 4 * (b - a) / (n : ℝ) := by
  have hm₀ (i : Fin 4) : 0 < m i := hn.trans_le (hm i)
  have hV : (0 : ℝ) < Fintype.card (BoxSite m) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hm₀ i⟩⟩)
  obtain ⟨hl, hu⟩ := boxGridCornerIntegralBounds m hm₀ f hf hmono
  refine ⟨sub_nonneg.mpr hl, (sub_le_sub_right hu _).trans ?_⟩
  rw [← sub_div]
  apply (div_le_iff₀ hV).2
  convert boxGridCornerGap hn hm f hab hF using 1; ring

end TruthMines.YangMills4DPlaquetteCorrelationLength
