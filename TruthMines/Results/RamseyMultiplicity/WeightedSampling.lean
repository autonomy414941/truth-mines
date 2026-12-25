module

public import TruthMines.Results.RamseyMultiplicity.Limit

/-!
# Sampling a quadratic colouring with nonuniform labels

Give every graph vertex an independent label from a finite rational
distribution. On any fixed set of t vertices the restrictions have the
same product distribution, including coincidences of labels.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

open Finset

variable {V : Type} [Fintype V] {w : V → ℚ} {t N : ℕ}

/-- The mass of a prescribed restriction factors over its coordinates. -/
theorem restriction_mass (hw : ∑ x, w x = 1)
    (e : Fin t → Fin N) (he : Function.Injective e) (z : Fin t → V) :
    ∑ f : Fin N → V, (∏ j, w (f j)) * indicator (f ∘ e = z) = ∏ i, w (z i) := by
  classical
  let K (j : Fin N) (x : V) := if ∀ i, e i = j → x = z i then w x else 0
  calc
    _ = ∑ f : Fin N → V, ∏ j, K j (f j) := by
      apply sum_congr rfl
      intro f _
      by_cases h : f ∘ e = z
      · have hk (j : Fin N) : K j (f j) = w (f j) :=
          ite_eq_left (by rintro i rfl; exact congrFun h i)
        simp only [hk, indicator, ite_eq_left h, mul_one]
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
        have hk : K (e i) (f (e i)) = 0 := ite_eq_right (fun H => hi (H i rfl))
        rw [show (∏ j, K j (f j)) = 0 from prod_eq_zero (mem_univ (e i)) hk]
        simp [indicator, h]
    _ = ∏ j, ∑ x, K j x := (Fintype.prod_sum K).symm
    _ = _ := by
      symm
      apply Fintype.prod_of_injective e he
      · intro j hj
        have hk (x : V) : K j x = w x := ite_eq_left (fun i hi => (hj ⟨i,hi⟩).elim)
        simpa only [hk] using hw
      · intro i
        have hk (x : V) : K (e i) x = if x = z i then w x else 0 := by
          unfold K
          simp [he.eq_iff]
        simp [hk]

theorem weighted_restriction (hw : ∑ x, w x = 1)
    (e : Fin t → Fin N) (he : Function.Injective e) (F : (Fin t → V) → ℚ) :
    ∑ f : Fin N → V, (∏ j, w (f j)) * F (f ∘ e) =
      ∑ z, (∏ i, w (z i)) * F z := by
  classical
  simp_rw [← restriction_mass hw e he, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp [indicator]

variable [AddCommGroup V]

theorem weighted_sample (Q : Quadratic V) (hw : ∑ x, w x = 1)
    {s : Finset (Fin N)} (hs : s.card = t) (ht : 2 ≤ t) :
    ∑ f : Fin N → V, (∏ j, w (f j)) *
        (2^(t.choose 2) * indicator (Monochromatic (colour Q f) s)) =
      count Q 1 t w + count Q (-1) t w := by
  let e : Fin t → Fin N := fun i => ((equivFinOfCardEq hs).symm i).val
  have he : Function.Injective e :=
    Subtype.val_injective.comp (equivFinOfCardEq hs).symm.injective
  have honto : ∀ j ∈ s, ∃ i, e i = j := by
    intro j hj
    exact ⟨equivFinOfCardEq hs ⟨j,hj⟩, by simp [e]⟩
  let F (z : Fin t → V) := (2:ℚ)^(t.choose 2) *
    (indicator (Hit Q 1 z) + indicator (Hit Q (-1) z))
  calc
    _ = ∑ f : Fin N → V, (∏ j, w (f j)) * F (f ∘ e) := by
      apply sum_congr rfl
      intro f _
      rw [mono_eq_hits Q f e he (fun i => ((equivFinOfCardEq hs).symm i).property) honto ht]
    _ = _ := by
      rw [weighted_restriction hw e he F, count_sum Q 1 (.inl rfl),
        count_sum Q (-1) (.inr rfl), ← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      unfold F
      ring

/-- Rational quadratic label distributions give upper bounds on the usual
limiting minimum, with both colours normalized by the fair edge probability. -/
theorem multiplicity_le_weighted (Q : Quadratic V) (hw : ∑ x, w x = 1)
    (hn : ∀ x, 0 ≤ w x) (ht : 2 ≤ t) :
    multiplicity t ≤ (((count Q 1 t w + count Q (-1) t w) / 2 : ℚ) : ℝ) *
      (2 / 2^(t.choose 2)) := by
  let C := count Q 1 t w + count Q (-1) t w
  have bound (N : ℕ) : (2:ℚ)^(t.choose 2) * minimum t N ≤ C * N.choose t := by
    have mass : (∑ f : Fin N → V, ∏ j, w (f j)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) x => w x)]
      simp [hw]
    calc
      _ = ∑ f : Fin N → V, (∏ j, w (f j)) * (2^(t.choose 2) * minimum t N) := by
        rw [← sum_mul, mass, one_mul]
      _ ≤ ∑ f : Fin N → V, (∏ j, w (f j)) * (2^(t.choose 2) * monoCount (colour Q f) t) := by
        apply sum_le_sum
        intro f _
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => hn _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast minimum_le t ⟨_, colour_symm Q f⟩
      _ = ∑ _s ∈ (univ : Finset (Fin N)).powersetCard t, C := by
        simp_rw [monoCount_sum, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ hs => weighted_sample Q hw (mem_powersetCard.mp hs).2 ht
      _ = _ := by simp [mul_comm]
  apply ciSup_le
  intro N
  apply (minDensity_mono t (le_max_left N t)).trans
  let M := max N t
  have hc : 0 < (M.choose t : ℝ) := by exact_mod_cast Nat.choose_pos (le_max_right N t)
  have hh : (2:ℝ)^(t.choose 2) * minimum t M ≤ (C : ℝ) * M.choose t := by
    exact_mod_cast bound M
  change (minimum t M : ℝ) / M.choose t ≤ ((C / 2 : ℚ) : ℝ) * _
  push_cast
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hc (by positivity)).mpr
  linarith

end TruthMines.Results.RamseyMultiplicity
