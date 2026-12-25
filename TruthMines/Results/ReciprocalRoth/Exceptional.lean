module

public import TruthMines.Results.ReciprocalRoth.Fibers
public import TruthMines.Results.ReciprocalRoth.Moment

/-!
# Exceptional triples

On either diagonal the sum of absolute weights is ‖h‖₁ ‖h‖₂². On the
remaining locus L = 0 the same upper bound follows from an involution
for each middle index. All norms in this file use counting measure.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

open Finset

noncomputable section

variable {F : Type*}

def weight (h : F → ℝ) (p : F × F × F) := h p.1 * h p.2.1 * h p.2.2

theorem weight_energy [Fintype F] (h : F → ℝ) : energy (weight h) = energy h ^ 3 := by
  simp only [energy, Fintype.sum_prod_type, weight, mul_pow, ← mul_sum, ← sum_mul]
  ring

variable [Field F]

/-- On L = 0 the last coordinate is determined by the first two.
Use total inversion to extend the resulting permutation across x = y. -/
private def last (c y x : F) := y + c / (x - y)

private theorem last_of_zero {x y z c : F} (hc : c ≠ 0) (he : lower c x y z = 0) :
    z = last c y x := by
  have hn : x - y ≠ 0 := by
    intro h
    exact hc (by simpa [lower, h] using he)
  unfold last
  rw [← sub_eq_iff_eq_add', eq_div_iff hn]
  unfold lower at he
  linear_combination -he

private theorem last_involutive {c : F} (hc : c ≠ 0) (y : F) :
    Function.Involutive (last c y) := by
  intro x
  simp [last, div_div_cancel₀ hc]

variable [Fintype F] [DecidableEq F]

private theorem graph_sum (h : F → ℝ) {c : F} (hc : c ≠ 0) :
    (∑ p : F × F × F, if p.2.2 = last c p.2.1 p.1 then |weight h p| else 0) ≤
      (∑ y, |h y|) * energy h := by
  simp only [Fintype.sum_prod_type, Fintype.sum_ite_eq']
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro y _
  have ep := energy_perm h ((last_involutive hc y).toPerm _)
  change (∑ x, h (last c y x) ^ 2) = energy h at ep
  calc
    _ ≤ ∑ x, |h y| * ((h x ^ 2 + h (last c y x) ^ 2) / 2) := by
      apply sum_le_sum
      intro x _
      simp only [weight, abs_mul]
      rw [mul_comm |h x|, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := sq_nonneg (|h x| - |h (last c y x)|)
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    _ = _ := by
      rw [← mul_sum, ← sum_div, sum_add_distrib, ep, ← energy]
      ring

private theorem exceptional_mass {c : F} (hc : c ≠ 0) (h : F → ℝ)
    (s : Finset (F × F × F)) (hs : ∀ p ∈ s, ¬Regular c p) :
    (∑ p ∈ s, |weight h p|) ≤ 3 * (∑ y, |h y|) * energy h := by
  let a (p : F × F × F) := if p.1 = p.2.1 then |weight h p| else 0
  let b (p : F × F × F) := if p.2.1 = p.2.2 then |weight h p| else 0
  let d (p : F × F × F) := if p.2.2 = last c p.2.1 p.1 then |weight h p| else 0
  have ha : (∑ p, a p) = (∑ y, |h y|) * energy h := by
    rw [Fintype.sum_prod_type_right]
    simp only [a, Fintype.sum_ite_eq', Fintype.sum_prod_type, weight, abs_mul, ← sq, sq_abs,
      ← mul_sum, ← sum_mul, energy]
    ring
  have hb : (∑ p, b p) = (∑ y, |h y|) * energy h := by
    simp only [b, Fintype.sum_prod_type, Fintype.sum_ite_eq, weight, abs_mul, mul_assoc,
      ← sq, sq_abs, ← mul_sum, ← sum_mul, energy]
  calc
    _ ≤ ∑ p ∈ s, (a p + b p + d p) := by
      apply sum_le_sum
      rintro ⟨x, y, z⟩ hp
      have hh := hs _ hp
      have ha' : 0 ≤ a (x,y,z) := by unfold a; split <;> simp
      have hb' : 0 ≤ b (x,y,z) := by unfold b; split <;> simp
      have hd' : 0 ≤ d (x,y,z) := by unfold d; split <;> simp
      by_cases hxy : x = y
      · rw [show a (x,y,z) = |weight h (x,y,z)| by simp [a, hxy]]
        linarith
      by_cases hyz : y = z
      · rw [show b (x,y,z) = |weight h (x,y,z)| by simp [b, hyz]]
        linarith
      have he : lower c x y z = 0 := by
        by_contra hn
        exact hh ⟨hxy, hyz, hn⟩
      rw [show d (x,y,z) = |weight h (x,y,z)| by simp [d, last_of_zero hc he]]
      linarith
    _ ≤ ∑ p, (a p + b p + d p) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro p _ _
      unfold a b d
      split_ifs <;> positivity
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ha, hb]
      have hd : (∑ p, d p) ≤ (∑ y, |h y|) * energy h := graph_sum h hc
      linarith

theorem exceptional_bound {c : F} (hc : c ≠ 0) (h : F → ℝ)
    (s : Finset (F × F × F)) (hs : ∀ p ∈ s, ¬Regular c p)
    (K : F × F × F → ℝ) {B : ℝ} (hK : ∀ p, K p ^ 2 ≤ B) :
    (∑ p ∈ s, weight h p * K p) ^ 2 ≤
      9 * (Fintype.card F : ℝ) * energy h ^ 3 * B := by
  obtain ⟨r, _, hr⟩ := exists_max_image univ (fun p => |K p|) univ_nonempty
  have h₁ : (∑ x, |h x|) ^ 2 ≤ (Fintype.card F : ℝ) * energy h := by
    simpa [energy] using cauchy (fun _ : F => 1) (fun x => |h x|)
  have hh := energy_nonneg h
  have ha : |∑ p ∈ s, weight h p * K p| ≤ 3 * (∑ y, |h y|) * energy h * |K r| := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ p ∈ s, |weight h p| * |K r| := by
        refine sum_le_sum fun p _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hr _ (mem_univ _)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (exceptional_mass hc h s hs) (abs_nonneg _)
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  simp only [sq_abs, mul_pow] at he
  calc
    _ ≤ _ := he
    _ ≤ 3 ^ 2 * ((Fintype.card F : ℝ) * energy h) * energy h ^ 2 * B := by
      gcongr
      exact hK r
    _ = _ := by ring

end
end TruthMines.Results.ReciprocalRoth
