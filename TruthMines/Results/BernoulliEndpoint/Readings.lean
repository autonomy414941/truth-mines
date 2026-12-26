module

public import TruthMines.Results.BernoulliEndpoint.Phase
public import TruthMines.Results.BernoulliEndpoint.Five

/-!
# Error estimates from five readings of a multiplied phase
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def bad (χ : AddChar G ℂ) (D : ℕ) (y : G) : Prop := 1 < D * err χ y

def miss (χ : AddChar G ℂ) (D m : ℕ) (x : G) : ℝ :=
  flag (2 < D * err χ (m • x))

def fee (χ : AddChar G ℂ) (D m : ℕ) (a : Five G) (x : G) :=
  vote (fun u ↦ flag (bad χ D (u - m • x))) a

lemma miss_bound (χ : AddChar G ℂ) (D m : ℕ) (a : Five G) (x y : G) :
    miss χ D m (x-y) ≤ fee χ D m a x + fee χ D m a y := by
  by_cases h : 2 < D * err χ (m • (x-y))
  · rw [miss, flag, ite_eq_left h]
    apply vote_cover
    intro u
    have hh := err_diff χ (u - m • y) (u - m • x)
    rw [show (u - m • y) - (u - m • x) = m • (x-y) by rw [smul_sub]; abel] at hh
    unfold bad
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D), h'.1, h'.2]
  · rw [miss, flag, ite_eq_right h]
    exact add_nonneg (vote_nn (fun u ↦ bad χ D (u - m • x)) _)
      (vote_nn (fun u ↦ bad χ D (u - m • y)) _)

omit [Fintype G] in
lemma bad_rate (q : Law G) (χ : AddChar G ℂ) (D : ℕ) :
    q.E (fun y ↦ flag (bad χ D y)) ≤ (D:ℝ)^2 * energy q χ := by
  rw [energy, ← q.mul]
  apply q.mono
  intro y _
  rw [flag]
  split
  next h =>
    unfold bad at h
    nlinarith [sq_nonneg (D * err χ y - 1)]
  next => positivity

omit [Fintype G] in
lemma fee_avg (q : Law G) (χ : AddChar G ℂ) (D m : ℕ) (x : G) :
    (copies q).E (fun y ↦ fee χ D m (each (fun z ↦ m • x + z) y) x) ≤
      10 * ((D:ℝ)^2 * energy q χ)^3 := by
  have he (y : Five G) : fee χ D m (each (fun z ↦ m • x + z) y) x =
      vote (fun u ↦ flag (bad χ D u)) y := by
    rcases y with ⟨a,b,c,d,e⟩
    simp [fee, each, vote]
  simp only [he]
  rw [vote_avg]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun y _ ↦ mul_nonneg (q.nn y) (flag_nn _))
      (bad_rate q χ D) _) (by norm_num)

lemma readings {ι : Type} (p q : Law G) (χ : ι → AddChar G ℂ)
    (s : Finset ι) (D m : ℕ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    Price p (fun x ↦ ∑ i ∈ s, w i * miss (χ i) D m x)
      (5 * ((output p q m).H - q.H) +
        ∑ i ∈ s, w i * (10 * ((D:ℝ)^2 * energy q (χ i))^3)) := by
  let f (a : Five G) (x : G) := ∑ i ∈ s, w i * fee (χ i) D m a x
  let u := output p q m
  refine ⟨Five G,copies u,f,?_,?_⟩
  · intro a x y
    unfold f
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (miss_bound ..) (hw i hi)
  · rw [← charge_avg, ← p.mul, ← p.const (∑ i ∈ s,
        w i * (10 * ((D:ℝ)^2 * energy q (χ i))^3)), ← p.add]
    apply p.mono
    intro x hx
    refine ((transfer_signal p q m x hx).five (fun a ↦ f a x)).trans ?_
    apply add_le_add le_rfl
    unfold f
    rw [avg_sum]
    exact sum_le_sum fun i hi ↦ by
      rw [Law.mul]
      exact mul_le_mul_of_nonneg_left (fee_avg ..) (hw i hi)

end TruthMines.Results.BernoulliEndpoint
