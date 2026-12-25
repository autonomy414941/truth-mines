module

public import TruthMines.Results.WalshLower.Pair

/-!
# A four-copy selector with an extra bit of Fourier flatness
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mix (a b u v : ℝ) : ℝ := (a*(u+v)+b*(u-v))/2

def selector (f : Cub ι) : Cub ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  fun x => mix (f (L (L x))) (f (R (L x))) (f (L (R x))) (f (R (R x)))

private theorem mix_le {a b u v : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |mix a b u v| ≤ 1 := by
  have hh : |u+v| + |u-v| ≤ 2 := by
    have := abs_le.mp hu
    have := abs_le.mp hv
    rcases le_total 0 (u+v) with h | h <;> rcases le_total 0 (u-v) with k | k <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
  rw [mix, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num), one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_left (abs_nonneg _) hb)).trans hh

private theorem mix_sq (a b u v : ℝ) :
    mix a b u v ^ 2 =
      (a^2 * (u+v)^2 + b^2 * (u-v)^2 + (2*a*b) * (u^2-v^2))/4 := by unfold mix; ring

private theorem mix_energy (a b u v : Cub ι) {B : ℝ}
    (ha : energy a = B) (hb : energy b = B) (hu : energy u = B) (hv : energy v = B) :
    energy (fun x => mix (a (L x)) (b (L x)) (u (R x)) (v (R x))) = B^2 := by
  have he : (𝔼 x, (u x + v x)^2) + (𝔼 x, (u x - v x)^2) = 4*B := by
    rw [← expect_add_distrib]
    calc
      _ = 𝔼 x, (2 * u x ^ 2 + 2 * v x ^ 2) := expect_congr rfl fun _ _ => by ring
      _ = _ := by
        unfold energy at hu hv
        rw [expect_add_distrib, ← mul_expect, ← mul_expect, hu, hv]
        ring
  unfold energy at *
  simp only [mix_sq, div_eq_mul_inv, ← expect_mul, expect_add_distrib]
  rw [split_expect (fun x => a x ^ 2) (fun x => (u x + v x)^2),
      split_expect (fun x => b x ^ 2) (fun x => (u x - v x)^2),
      split_expect (fun x => 2 * a x * b x) (fun x => u x ^ 2 - v x ^ 2),
      expect_sub_distrib, hu, hv, ha, hb]
  linear_combination B/4*he

theorem selector_energy (f : Cub ι) : energy (selector f) = energy f ^ 2 := by
  have h₁ : energy (fun x => f (L x)) = energy f := by
    simpa only [mul_one, Fintype.expect_const, energy] using
      split_expect (fun x => (f x)^2) (fun _ => 1)
  have h₂ : energy (fun x => f (R x)) = energy f := by
    simpa only [one_mul, Fintype.expect_const, energy] using
      split_expect (fun _ => 1) (fun x => (f x)^2)
  exact mix_energy (ι := ι ⊕ ι) (fun x => f (L x)) (fun x => f (R x))
    (fun x => f (L x)) (fun x => f (R x)) h₁ h₂ h₁ h₂

private theorem mix_coeff (a b u v : Cub ι) (s : ι ⊕ ι → Bool) :
    coeff (fun x => mix (a (L x)) (b (L x)) (u (R x)) (v (R x))) s =
      mix (coeff a (L s)) (coeff b (L s)) (coeff u (R s)) (coeff v (R s)) := by
  have he (a b u v : ℝ) : mix a b u v = (a*u + a*v + b*u - b*v)*(1/2) := by
    unfold mix; ring
  rw [he, ← split_coeff, ← split_coeff, ← split_coeff, ← split_coeff]
  simp only [coeff, he, mul_assoc, sub_mul, add_mul, expect_add_distrib,
    expect_sub_distrib]
  simp only [mul_comm (1/2:ℝ), ← mul_assoc, ← expect_mul]

theorem selector_coeff (f : Cub ι) (s : (ι ⊕ ι) ⊕ (ι ⊕ ι) → Bool) :
    coeff (selector f) s =
    mix (coeff (fun x => f (L x)) (L s)) (coeff (fun x => f (R x)) (L s))
      (coeff (fun x => f (L x)) (R s)) (coeff (fun x => f (R x)) (R s)) :=
  mix_coeff (fun x => f (L x)) (fun x => f (R x))
    (fun x => f (L x)) (fun x => f (R x)) s

private theorem mix_bound {a b u v A : ℝ} (h : |a| + |b| ≤ A) (k : |u| + |v| ≤ A) :
    |mix a b u v| ≤ A^2/2 := by
  rw [mix, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |a| * A + |b| * A :=
      add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans k) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans k) (abs_nonneg _))
    _ ≤ _ := by
      rw [← add_mul, sq]
      exact mul_le_mul_of_nonneg_right h ((by positivity : 0 ≤ |a| + |b|).trans h)

theorem Seed.step {d : ℕ} {A B : ℝ} {f : Cub ι} (h : Seed f d A B) :
    Seed (selector f) (2*d) (A^2/2) (B^2) := by
  refine ⟨fun _ => mix_le (h.bounded _) (h.bounded _) (h.bounded _) (h.bounded _),
    ?_, ?_, ?_, (selector_energy f).trans (congrArg (· ^ 2) h.mass)⟩
  · rw [selector_coeff, (copy_coeff _ _).1, (copy_coeff _ _).2]
    have h₀ : coeff f (L (L (fun _ => false))) = 0 := h.centered
    have h₁ : coeff f (R (L (fun _ => false))) = 0 := h.centered
    rw [h₀, h₁]
    simp [mix]
  · intro s hs
    rw [selector_coeff]
    rw [split_wt] at hs
    by_cases hw : d < wt (L s)
    · rw [(copies_degree h _ hw).1, (copies_degree h _ hw).2]
      simp [mix]
    · have h' : d < wt (R s) := by omega
      rw [(copies_degree h _ h').1, (copies_degree h _ h').2]
      simp [mix]
  · intro s
    rw [selector_coeff]
    exact mix_bound (only_one h _) (only_one h _)

theorem Attain.step {n d : ℕ} {A B : ℝ} (h : Attain n d A B) :
    Attain (4*n) (2*d) (A^2/2) (B^2) := by
  obtain ⟨hs,hf⟩ := h
  exact .mk (by simp only [Fintype.card_sum, hs]; omega) hf.step

/-- After three selector steps, the Fourier amplitude is 128 times smaller
than the lattice spacing of a ternary-valued function of this degree. -/
theorem seed_eight (r : ℕ) [NeZero r] :
    Attain (192*r) (8*r) (1/2^(8*r+7)) ((1-1/2^r)^8) := by
  have hh := (ternary r).step.step.step
  rw [show 4*(4*(4*(3*r))) = 192*r by ring, show 2*(2*(2*r)) = 8*r by ring] at hh
  convert hh using 1
  · rw [pow_add, Nat.mul_comm 8 r, pow_mul]; ring
  · ring

end TruthMines.Results.WalshLower
