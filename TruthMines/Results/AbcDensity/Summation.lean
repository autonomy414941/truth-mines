module

public import TruthMines.Results.AbcDensity.Repetitions
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Summing the area bounds

The main terms sum to a product of three tilted radical sums.
The additive errors cost one per possible vector of repetitions.
-/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {N : ℕ} {a b c Y X : ℝ} {S : Finset RawTriple}

lemma cube_sum (N : ℕ) (Y : ℝ) (f g h : ℕ → ℝ) :
    ∑ t ∈ cube N, Y * f t.1 * g t.2.1 * h t.2.2 =
      Y * (∑ i ∈ Icc 1 N, f i) * (∑ j ∈ Icc 1 N, g j) * (∑ k ∈ Icc 1 N, h k) := by
  simp only [cube,sum_product,← mul_sum,← sum_mul]

lemma area_sum (s : Finset RawTriple) (hx : 1 ≤ log X) (hY : 0 ≤ Y) (hS : S ⊆ cube N)
    (hs : ∀ t ∈ s, Admissible t ∧ (t.2.2:ℝ) ≤ X ∧ repeats t ∈ S ∧
      area t ≤ allowance a b c Y (repeats t)) :
    (#s:ℝ) ≤ 5*log X * ((#S:ℝ) + Y * total a N * total b N * total c N) := by
  have hm : Set.MapsTo repeats (s : Set RawTriple) (S : Set RawTriple) :=
    fun t ht => (hs t ht).2.2.1
  let f (u : RawTriple) := Y * mass a u.1 * mass b u.2.1 * mass c u.2.2
  have hu : ∑ u ∈ S, f u ≤ Y * total a N * total b N * total c N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hS (fun u _ _ => ?_))
      (cube_sum N Y (mass a) (mass b) (mass c)).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hY (mass_nonneg ..))
      (mass_nonneg ..)) (mass_nonneg ..)
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ u ∈ S, 5*log X * (1 + f u) := by
      apply sum_le_sum
      intro u hu
      unfold f
      rw [← allowance_div (hS hu)]
      apply area_count _ hx (by unfold allowance; positivity) (moduli_pos (hS hu))
      intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨ha,hb,_,hc⟩ := hs t ht
      rw [← he]
      exact ⟨ha,hb,moduli_dvd ha,hc⟩
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hu _) (by linarith)

def modest (X : ℝ) : Finset RawTriple :=
  (cube ⌊X⌋₊).filter fun u => (volume u:ℝ) ≤ X

lemma harmonic_cutoff (hx : 1 ≤ X) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, (n:ℝ)⁻¹ ≤ 1+log X := by
  have hp : (0:ℝ) < ⌊X⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  have hh := harmonic_le_one_add_log ⌊X⌋₊
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  exact hh.trans (add_le_add_right (log_le_log hp (Nat.floor_le (zero_le_one.trans hx))) _)

lemma modest_card (hx : 1 ≤ X) :
    (#(modest X):ℝ) ≤ X*(1+log X)^3 := by
  have hx₀ := zero_lt_one.trans_le hx
  let N := ⌊X⌋₊
  let f (n : ℕ) := (n:ℝ)⁻¹
  have he : ∑ n ∈ Icc 1 N, f n ≤ 1 + log X := harmonic_cutoff hx
  have hn : 0 ≤ ∑ n ∈ Icc 1 N, f n := sum_nonneg fun _ _ => by unfold f; positivity
  calc
    _ = ∑ _u ∈ modest X, (1:ℝ) := by simp
    _ ≤ ∑ u ∈ modest X, X * f u.1 * f u.2.1 * f u.2.2 := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
      obtain ⟨ha,hb,hc⟩ := cube_pos hu₁
      simp only [volume,Nat.cast_mul] at hu₂
      unfold f
      field_simp
      linarith only [hu₂]
    _ ≤ ∑ u ∈ cube N, X * f u.1 * f u.2.1 * f u.2.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by unfold f; positivity
    _ ≤ _ := by
      rw [cube_sum,show X*(1+log X)^3 =
        X*(1+log X)*(1+log X)*(1+log X) by ring]
      have := log_nonneg hx
      gcongr

end TruthMines.Results.AbcDensity
