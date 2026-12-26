module

public import TruthMines.Results.HorizontalMinimumLocus.Characters

/-!
# Fourier coefficient extraction by summing over a generator grid
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HorizontalMinimumLocus

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

variable {m : ℕ → ℕ} {s : Finset ℕ}

theorem pattern_le (c : Finset ℕ → ℤ_[p]) (s : Finset ℕ) (χ : Character p m) :
    ‖pattern c s χ‖ ≤ 1 := by
  apply bound_sum zero_le_one
  intro A _
  have h : ‖∏ i ∈ A, full χ i‖ ≤ 1 := by
    rcases full_prod χ A with ha|ha <;> simp [ha]
  rw [norm_mul, scalar_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (PadicInt.norm_le_one _)

private theorem pattern_insert (c : Finset ℕ → ℤ_[p]) {i : ℕ} (hi : i ∉ s)
    (ψ χ : Character p m) (hs : OnCoords ψ {i}) (n : ℕ) :
    pattern c (insert i s) (ψ^n * χ) =
      pattern c s χ + full (ψ^n * χ) i * pattern (fun A ↦ c (insert i A)) s χ := by
  have e (A : Finset ℕ) (hA : A ∈ s.powerset) :
      ∏ j ∈ A, full (ψ^n * χ) j = ∏ j ∈ A, full χ j := by
    apply prod_congr rfl
    intro j hj
    have hj' : j ∉ ({i} : Finset ℕ) := by
      rw [mem_singleton]
      rintro rfl
      exact hi (mem_powerset.mp hA hj)
    simp [full, hs.off hj']
  unfold pattern
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  · exact sum_congr rfl (fun A hA ↦ by rw [e A hA])
  · apply sum_congr rfl
    intro A hA
    rw [prod_insert (fun h ↦ hi (mem_powerset.mp hA h)), e A hA, mul_left_comm]

private theorem pattern_step (c : Finset ℕ → ℤ_[p]) {i : ℕ} (hi : i ∉ s)
    (ψ χ : Character p m) (hs : OnCoords ψ {i}) (ht : OnCoords χ s)
    (hψ : IsPrimitiveRoot (ψ (axis p m i)) (p^(m i+1))) :
    Red (∑ n ∈ range p, pattern c (insert i s) (ψ^n * χ))
      (pattern (fun A ↦ - c (insert i A)) s χ) := by
  have hf : ∑ n ∈ range p, full (ψ^n * χ) i = (p : ℂ_[p]) - 1 := by
    have hp := (Fact.out : p.Prime).pos
    rw [← sum_erase_add (range p) _ (mem_range.mpr hp)]
    have h0 : full (ψ^0 * χ) i = 0 := by simp [full, ht.off hi]
    rw [h0, add_zero]
    have hn : ∀ n ∈ (range p).erase 0, full (ψ^n * χ) i = 1 := by
      intro n h
      obtain ⟨hn, hp'⟩ := mem_erase.mp h
      apply axis_generator hψ _ (ht.off hi)
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (mem_range.mp hp')
    rw [sum_congr rfl hn, sum_const, card_erase_of_mem (mem_range.mpr hp), card_range,
      nsmul_eq_mul, mul_one, Nat.cast_sub hp, Nat.cast_one]
  let d := fun A ↦ c (insert i A)
  have he : pattern (fun A ↦ - c (insert i A)) s χ = -pattern d s χ := by
    simp [pattern, d, sum_neg_distrib]
  simp_rw [pattern_insert c hi ψ χ hs]
  rw [sum_add_distrib, ← sum_mul, hf, sum_const, card_range, nsmul_eq_mul, he]
  refine ⟨by rw [norm_neg]; exact pattern_le _ _ _, ?_⟩
  change ‖(p : ℂ_[p]) * pattern c s χ + (p-1 : ℂ_[p]) * pattern d s χ - -pattern d s χ‖ < 1
  rw [show (p : ℂ_[p]) * pattern c s χ + (p-1 : ℂ_[p]) * pattern d s χ - -pattern d s χ =
    (p : ℂ_[p]) * (pattern c s χ + pattern d s χ) by ring, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (bound_add (pattern_le _ _ _)
    (pattern_le _ _ _))).trans_lt (prime_small p)


private def lineSum (ψ : ℕ → Character p m) (i : ℕ) (x : Horizontal p m) : ℂ_[p] :=
  ∑ n ∈ range p, (ψ i x)^n

/-- Eliminating a coordinate kills the part of the indicator polynomial
independent of it and negates the coefficient of its indicator. -/
private theorem extract (ψ : ℕ → Character p m) (hs : ∀ i, OnCoords (ψ i) {i})
    (hp : ∀ i, IsPrimitiveRoot (ψ i (axis p m i)) (p^(m i+1)))
    (X : Finset (Horizontal p m)) (s : Finset ℕ)
    (w : Horizontal p m → ℂ_[p]) (c : Finset ℕ → ℤ_[p])
    (h : ∀ χ, OnCoords χ s → Red (∑ x ∈ X, w x * χ x) (pattern c s χ)) :
    Red (∑ x ∈ X, w x * ∏ i ∈ s, lineSum ψ i x)
      ((-1 : ℂ_[p]) ^ s.card * scalars p (c s)) := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simpa [pattern] using h 1 (on_one ∅)
  | @insert i s hi ih =>
    have hstep (χ : Character p m) (hχ : OnCoords χ s) :
        Red (∑ x ∈ X, w x * lineSum ψ i x * χ x)
          (pattern (fun A ↦ - c (insert i A)) s χ) := by
      have ht (n : ℕ) : OnCoords ((ψ i)^n * χ) (insert i s) :=
        (((hs i).pow n).mono (singleton_subset_iff.mpr (mem_insert_self _ _))).mul
          (hχ.mono (subset_insert _ _))
      have hr := (Red.sum (s := range p) (fun n _ ↦ h _ (ht n))).trans
        (pattern_step c hi (ψ i) χ (hs i) hχ (hp i))
      rw [sum_comm] at hr
      simpa only [lineSum, AddChar.mul_apply, AddChar.pow_apply, mul_sum, sum_mul, mul_assoc]
        using hr
    have hr := ih _ _ hstep
    rw [card_insert_of_notMem hi, pow_succ]
    simp only [prod_insert hi, map_neg, mul_assoc, mul_one, neg_mul, mul_neg] at hr ⊢
    exact hr

private theorem grid_bound (ψ : ℕ → Character p m) (he : ∀ i, (ψ i) ^ p^(m i + 1) = 1)
    (x : Horizontal p m) {a : ℕ} (hw : ¬ WithinWeight p m a s) :
    ‖∏ i ∈ s, lineSum ψ i x‖ < ‖(p : ℂ_[p]) ^ a‖ := by
  let N := s.sup m
  have h (i : ℕ) (hi : i ∈ s) :
      ‖lineSum ψ i x‖ ^ (p^N) ≤ ‖(p : ℂ_[p])‖ ^ p^(N - m i) := by
    have hx : ψ i x ^ p^(m i+1) = 1 := by
      rw [← AddChar.pow_apply, he i, AddChar.one_apply]
    calc
      _ = (‖lineSum ψ i x‖ ^ (p^m i)) ^ p^(N - m i) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (show m i ≤ N from le_sup hi)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (geom_bound hx) _
  apply lt_of_pow_lt_pow_left₀ (p^N) (norm_nonneg _)
  rw [norm_prod, ← prod_pow, norm_pow, ← pow_mul]
  refine (prod_le_prod₀ (fun _ _ ↦ by positivity) h).trans_lt ?_
  rw [prod_pow_eq_pow_sum]
  exact pow_lt_pow_right_of_lt_one₀ (prime_pos p) (prime_small p) (lt_of_not_ge hw)

theorem necessary {μ : Measure p m} {a : ℕ} {c : Finset ℕ → ℤ_[p]}
    (h : Realizes μ a c) (s : Finset ℕ) (hw : ¬ WithinWeight p m a s) : ‖c s‖ < 1 := by
  choose ψ hs hp he using coordinate_exists p m
  let z := μ.layer s
  let w (x : Horizontal p m) := scalars p (z.coeff x) / (p : ℂ_[p]) ^ a
  have h₀ (χ : Character p m) (ht : OnCoords χ s) :
      Red (∑ x ∈ z.coeff.support, w x * χ x) (pattern c s χ) := by
    refine ⟨pattern_le _ _ _, ?_⟩
    have hz := h s χ ht
    rw [evaluation_sum, div_eq_mul_inv, sum_mul] at hz
    simpa only [w, z, div_eq_mul_inv, mul_right_comm] using hz
  have h₁ := (extract ψ hs hp z.coeff.support s w c h₀).2
  have h₂ : ‖∑ x ∈ z.coeff.support, w x * ∏ i ∈ s, lineSum ψ i x‖ < 1 := by
    apply small_sum zero_lt_one
    intro x _
    rw [show w x * ∏ i ∈ s, lineSum ψ i x =
      scalars p (z.coeff x) * (∏ i ∈ s, lineSum ψ i x) / (p : ℂ_[p]) ^ a by
        unfold w; rw [div_mul_eq_mul_div], norm_div, norm_mul, scalar_norm,
      div_lt_one (norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr
        (Fact.out : p.Prime).ne_zero)))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt
      (grid_bound ψ he x hw)
  simpa [norm_mul, norm_pow, scalar_norm] using small_sub h₂ h₁

end TruthMines.Results.HorizontalMinimumLocus
