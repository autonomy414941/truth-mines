module

public import TruthMines.Results.PeriodCodimension.Statement
public import TruthMines.Results.PeriodCodimension.Urn
import Mathlib.Tactic.Ring

/-! Exchangeable draws and a coupling of two uniform degree layers. -/

public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial Finset Function


noncomputable section

variable {σ : Type*} [Fintype σ]

private abbrev Pair (σ : Type*) := (σ →₀ ℕ) → (σ →₀ ℕ) → ℚ

private def stepL (F : Pair σ) (x y : σ →₀ ℕ) : ℚ :=
  ∑ i, chance (x+y) i * F (x + Finsupp.single i 1) y

private def stepR (F : Pair σ) (x y : σ →₀ ℕ) : ℚ :=
  ∑ i, chance (x+y) i * F x (y + Finsupp.single i 1)

private theorem exchange (x : σ →₀ ℕ) (i j : σ) :
    chance x i * chance (x + Finsupp.single i 1) j =
      chance x j * chance (x + Finsupp.single j 1) i := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  simp [chance, h, Ne.symm h]
  ring

private theorem exchange_ops :
    Function.Commute (stepL (σ := σ)) stepR := by
  intro F
  funext x y
  simp only [stepL, stepR, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, ← mul_assoc, add_right_comm x (Finsupp.single i 1) y,
    ← add_assoc x y (Finsupp.single j 1), exchange]

private theorem left_zero :
    Semiconj (fun F : Pair σ => fun x => F x 0) stepL draw := by
  intro F
  funext x
  simp [stepL, draw]

private theorem right_zero :
    Semiconj (fun F : Pair σ => fun y => F 0 y) stepR draw := by
  intro F
  funext y
  simp [stepR, draw]

private theorem both :
    Semiconj (fun f : (σ →₀ ℕ) → ℚ => fun x y => f (x+y)) draw stepR := by
  intro f
  funext x y
  simp [draw, stepR, add_assoc]

private def joint (a b : ℕ) (F : Pair σ) : ℚ := stepL^[a] (stepR^[b] F) 0 0

private theorem joint_sum (a b : ℕ) (f : (σ →₀ ℕ) → ℚ) :
    joint a b (fun x y => f (x+y)) = draw^[a+b] f 0 := by
  unfold joint
  rw [iterate_add_apply, ← (both.iterate_right b) f]
  have h := (left_zero.iterate_right a) (fun x y => draw^[b] f (x+y))
  simpa using congrFun h (0 : σ →₀ ℕ)

private theorem joint_left [Nonempty σ] (a b : ℕ) (f : (σ →₀ ℕ) → ℚ) :
    joint a b (fun x _ => f x) = draw^[a] f 0 := by
  have h : stepR (fun (x : σ →₀ ℕ) _ => f x) = (fun x _ => f x) := by
    funext x y
    simp [stepR, ← sum_mul, chance_sum]
  unfold joint
  rw [iterate_fixed h b]
  exact congrFun ((left_zero.iterate_right a) (fun x _ => f x)) 0

private theorem joint_right [Nonempty σ] (a b : ℕ) (f : (σ →₀ ℕ) → ℚ) :
    joint a b (fun _ y => f y) = draw^[b] f 0 := by
  have h : stepL (fun _ y => f y) = (fun _ y => f y) := by
    funext x y
    simp [stepL, ← sum_mul, chance_sum]
  unfold joint
  rw [(exchange_ops.iterate_iterate a b) _, iterate_fixed h a]
  exact congrFun ((right_zero.iterate_right b) (fun _ y => f y)) 0

private theorem joint_add (a b : ℕ) (F G : Pair σ) :
    joint a b (F+G) = joint a b F + joint a b G := by
  have h (A : Pair σ → Pair σ) (ha : ∀ X Y, A (X+Y) = A X + A Y)
      (n : ℕ) (X Y : Pair σ) : A^[n] (X+Y) = A^[n] X + A^[n] Y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply' _ _ X,
        iterate_succ_apply' _ _ Y, ih, ha]
  unfold joint
  have hl (X Y : Pair σ) : stepL (X+Y) = stepL X + stepL Y := by
    funext x y
    simp [stepL, mul_add, sum_add_distrib]
  have hr (X Y : Pair σ) : stepR (X+Y) = stepR X + stepR Y := by
    funext x y
    simp [stepR, mul_add, sum_add_distrib]
  rw [h stepR hr, h stepL hl]
  rfl

private theorem joint_le (a b : ℕ) (F G : Pair σ)
    (h : ∀ x y : σ →₀ ℕ, x.degree = a → y.degree = b → F x y ≤ G x y) :
    joint a b F ≤ joint a b G := by
  have h₂ (j : ℕ) (x y : σ →₀ ℕ) (hx : x.degree = a) (hy : y.degree + j = b) :
      stepR^[j] F x y ≤ stepR^[j] G x y := by
    induction j generalizing y with
    | zero => exact h x y hx (by simpa using hy)
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (ih (y + Finsupp.single i 1) (by rw [map_add, Finsupp.degree_single]; omega))
        (chance_nn _ _)
  have h₁ (i : ℕ) (x : σ →₀ ℕ) (hx : x.degree + i = a) :
      stepL^[i] (stepR^[b] F) x 0 ≤ stepL^[i] (stepR^[b] G) x 0 := by
    induction i generalizing x with
    | zero => exact h₂ b x 0 (by simpa using hx) (by simp)
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (ih (x + Finsupp.single j 1) (by rw [map_add, Finsupp.degree_single]; omega))
        (chance_nn _ _)
  exact h₁ a 0 (by simp)

/-- The mean of f on degree a+b is bounded by the sum of the means
of g and h in degrees a and b when the inequality holds on every split. -/
theorem split_means [Nonempty σ] (a b : ℕ) (f g h : (σ →₀ ℕ) → ℚ)
    (hp : ∀ x ∈ layer σ a, ∀ y ∈ layer σ b, f (x+y) ≤ g x + h y) :
    (∑ z ∈ layer σ (a+b), f z) / (layer σ (a+b)).card ≤
      (∑ x ∈ layer σ a, g x) / (layer σ a).card +
      (∑ y ∈ layer σ b, h y) / (layer σ b).card := by
  rw [← draw_uniform, ← draw_uniform, ← draw_uniform, ← joint_sum,
    ← joint_left a b, ← joint_right a b h, ← joint_add]
  exact joint_le _ _ _ _ fun x y hx hy =>
    hp x (mem_layer.mpr hx) y (mem_layer.mpr hy)

end

end TruthMines.Results.PeriodCodimension
