module

public import TruthMines.Results.MixedBasisBalance.Signs

/-!
# Detecting mass near the origin by cosine powers

The product of L-th powers of cosines has a finite Fourier expansion obtained
by taking L independent signs per coordinate. There are at most (L+1)^k
distinct frequencies. Translate the frequencies so a most probable one moves
to zero. This yields a lower bound for the expectation of the *absolute* product.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset Real
open scoped BigOperators Classical

variable {k L : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem popular {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] (f : Ω → J) :
    ∃ z, 1 / (Fintype.card J : ℝ) ≤ 𝔼 x, if f x = z then (1:ℝ) else 0 := by
  let c := 1 / (Fintype.card J : ℝ)
  have he : ∑ _z : J, c ≤ ∑ z : J, 𝔼 x, if f x = z then (1:ℝ) else 0 := by
    rw [← expect_sum_comm]
    simp [c]
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty he
  exact ⟨z,hz⟩

private abbrev Label (k L : ℕ) := Fin k → Fin (L+1)

private def counts (σ : Fin k × Fin L → Bool) : Label k L :=
  fun i => ⟨(univ.filter fun j => σ (i,j)).card, Nat.lt_succ_of_le
    ((card_filter_le _ _).trans (by simp))⟩

private def freq (m : ℝ) (z : Label k L) (i : Fin k) : ℝ :=
  (2 * (z i).val - (L:ℝ)) / m

private theorem phase (m : ℝ) (σ : Fin k × Fin L → Bool) (x : Fin k → ℝ) :
    ∑ p, bit (σ p) * (x p.1 / m) = ∑ i, freq m (counts σ) i * x i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hbit (b : Bool) : bit b = 2 * (if b then (1:ℝ) else 0) - 1 := by
    cases b <;> norm_num [bit]
  dsimp only
  rw [← sum_mul]
  simp only [hbit, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, freq, counts]
  ring

private theorem freq_bound {m : ℝ} (hm : 1 ≤ m) (z : Label k L) (i : Fin k) :
    |freq m z i| ≤ L := by
  have h : ((z i).val : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (z i).isLt
  have h₀ : (0:ℝ) ≤ (z i).val := by positivity
  rw [freq, abs_div, abs_of_pos (by linarith : 0 < m), div_le_iff₀ (by linarith)]
  exact le_trans (b := (L:ℝ)) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (le_mul_of_one_le_right (by positivity) hm)

/-- Localizing function on normalized Hamming weights. -/
def kernel (L : ℕ) (m : ℝ) (x : Fin k → ℝ) := ∏ i, |cos (x i / m)| ^ L

private theorem shifted_bound (m : ℝ) (z : Label k L) (x : Fin k → ℝ) :
    (𝔼 σ : Fin k × Fin L → Bool,
      cos (∑ i, (freq m (counts σ) i - freq m z i) * x i)) ≤ kernel L m x := by
  let β := -(∑ i, freq m z i * x i)
  let a := fun p : Fin k × Fin L => x p.1 / m
  have he (σ : Fin k × Fin L → Bool) :
      ∑ i, (freq m (counts σ) i - freq m z i) * x i = β + ∑ p, bit (σ p) * a p := by
    simp only [sub_mul, sum_sub_distrib, a, phase, β]
    ring
  simp_rw [he, cos_mean]
  rw [Fintype.prod_prod_type]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ?_
  simp [kernel, a, abs_prod, abs_pow]

theorem kernel_lower {m ε : ℝ} (hm : 1 ≤ m) (hε : 0 ≤ ε) (X : Ω → Fin k → ℝ)
    (h : ∀ t : Fin k → ℝ, (∀ i, |t i| ≤ 2*(L:ℝ)) →
      -ε ≤ 𝔼 x, cos (∑ i, t i * X x i)) :
    1 / ((L:ℝ)+1)^k - ε ≤ 𝔼 x, kernel L m (X x) := by
  obtain ⟨z,hz⟩ := popular (counts (k := k) (L := L))
  simp only [Label, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one] at hz
  let t (σ : Fin k × Fin L → Bool) (i : Fin k) := freq m (counts σ) i - freq m z i
  calc
    _ ≤ (𝔼 σ, if counts σ = z then (1:ℝ) else 0) - ε := sub_le_sub hz le_rfl
    _ = 𝔼 σ, ((if counts σ = z then (1:ℝ) else 0) - ε) := by
      rw [expect_sub_distrib, expect_const univ_nonempty]
    _ ≤ 𝔼 σ, 𝔼 x, cos (∑ i, t σ i * X x i) := by
      apply expect_le_expect
      intro σ _
      split_ifs with hσ
      · simp [t,hσ,hε]
      · rw [zero_sub]
        apply h
        intro i
        exact (abs_sub _ _).trans (by linarith [freq_bound hm (counts σ) i, freq_bound hm z i])
    _ ≤ _ := by
      rw [expect_comm]
      exact expect_le_expect fun x _ => shifted_bound m z (X x)

end TruthMines.Results.MixedBasisBalance
