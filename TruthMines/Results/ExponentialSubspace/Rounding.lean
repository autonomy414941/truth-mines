module

public import TruthMines.Results.ExponentialSubspace.Boxes

/-! # Rounding a small product to one of finitely many boxes -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Matrix Finset Filter

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ}
  {A B : ℕ} {q : ℝ} {w : ι → ℕ} {v : ι → ℝ}

/-- If rounding reaches the lower cutoff anywhere, even the largest
permitted values of all other coordinates are harmless. -/
private lemma clipped (hB : (A+1) * Fintype.card ι < B) (hw : ∀ i, w i ≤ B + A)
    {i : ι} (hi : w i = 0) : ∑ l, (w l + 1) < B * Fintype.card ι := by
  classical
  have hh : (∑ l, (w l + 1)) + (B+A) ≤ ∑ _l : ι, (B+A+1) := by
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun _ : ι => B+A+1) (mem_univ i),
      add_assoc, hi, zero_add, add_comm 1]
    exact Nat.add_le_add_right (sum_le_sum fun l _ => Nat.add_le_add_right (hw l) _) _
  rw [sum_const, card_univ, smul_eq_mul, mul_comm, add_assoc B, add_mul] at hh
  omega

private lemma uncut (hq : 1 < q)
    (hp : q^(2 * Fintype.card ι) * (∏ i, v i) < 1)
    (hm : ∀ i, q^(w i) ≤ q * (q^B * v i)) :
    ∑ i, (w i + 1) < B * Fintype.card ι := by
  have hq' := zero_lt_one.trans hq
  apply (pow_lt_pow_iff_right₀ hq).mp
  rw [← prod_pow_eq_pow_sum]
  have h (i : ι) : q^(w i + 1) ≤ q^2 * (q^B * v i) := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (hm i) hq'.le).trans (by ring_nf; exact le_rfl)
  refine (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i).trans_lt ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, ← pow_mul, ← pow_mul,
    mul_left_comm]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hp
    (show 0 < q^(B * Fintype.card ι) by positivity)

lemma round_weights (hB : (A+1) * Fintype.card ι < B) (hq : 1 < q)
    (hv : ∀ i, v i ≤ q^A) (hp : q^(2 * Fintype.card ι) * (∏ i, v i) < 1) :
    ∃ w : ι → ℕ, (∀ i, w i ≤ B+A) ∧ (∑ i, (w i + 1) < B * Fintype.card ι) ∧
      ∀ i, q^B * v i ≤ q^(w i) := by
  classical
  have hq' := zero_lt_one.trans hq
  have ht (i) : q^B * v i ≤ q^(B+A) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  have he (i) : ∃ n : ℕ, q^B * v i ≤ q^n := ⟨_, ht i⟩
  let w (i) := Nat.find (he i)
  have hw (i) : w i ≤ B+A := Nat.find_min' (he i) (ht i)
  refine ⟨w, hw, ?_, fun i => Nat.find_spec (he i)⟩
  by_cases hz : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hz
    exact clipped hB hw hi
  refine uncut hq hp fun i => ?_
  have hi : w i ≠ 0 := fun h => hz ⟨i,h⟩
  have hh : q^(w i - 1) < q^B * v i :=
    lt_of_not_ge (Nat.find_min (he i) (m := w i - 1) (by change w i - 1 < w i; omega))
  nth_rw 1 [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hh.le hq'.le


/-- The subspaces can be fixed simultaneously for all boxes, at all
sufficiently large scales. -/
theorem DiscreteBoxes.product_boxes (hD : DiscreteBoxes M) (A : ℕ) :
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, ‖(M *ᵥ fun i => x i) l‖ ≤ q^A) →
        q^(2 * Fintype.card ι) * (∏ i, ‖(M *ᵥ fun j => x j) i‖) < 1 →
        ∃ w ∈ W, (fun i => (x i : ℚ)) ∈ w := by
  classical
  let B := (A+1) * Fintype.card ι + 1
  let T : Finset (ι → ℕ) := (Fintype.piFinset (fun _ => range (B+A+1))).filter
    (fun b => ∑ i, (b i + 1) < B * Fintype.card ι)
  have hc (b : T) : ∑ i, (b.val i + 1) < B * Fintype.card ι :=
    (mem_filter.mp b.property).2
  choose W hW hw using fun b : T => hD.real_boxes (hc b)
  refine ⟨univ.image W, ?_, ?_⟩
  · intro w hw
    obtain ⟨b, _, rfl⟩ := mem_image.mp hw
    exact hW b
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_all.mpr hw] with q hq h
  intro x hx hp
  obtain ⟨b, hb, hs, he⟩ := round_weights (B := B) (Nat.lt_succ_self _) hq hx hp
  have ht : b ∈ T := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
    mem_range.mpr (Nat.lt_succ_of_le (hb i)), hs⟩
  exact ⟨_, mem_image_of_mem W (mem_univ ⟨b, ht⟩), h ⟨b, ht⟩ x he⟩

/-- The subspaces can be fixed simultaneously for all boxes, at all
sufficiently large scales. -/
theorem product_boxes (A : ℕ) (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField) :
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, ‖(M *ᵥ fun i => x i) l‖ ≤ q^A) →
        q^(2 * Fintype.card ι) * (∏ i, ‖(M *ᵥ fun j => x j) i‖) < 1 →
        ∃ w ∈ W, (fun i => (x i : ℚ)) ∈ w :=
  (discrete_boxes hM hE).product_boxes A

end TruthMines.ExponentialSubspace
