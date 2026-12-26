module

public import TruthMines.Results.AdderCube.Operator

/-!
# Reverse Minkowski for the three real rows of the transform
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open TruthMines.Core.Analysis.ReverseMinkowski
open TruthMines.Core.InformationTheory.BinaryAdder

abbrev Sums (n : ℕ) := Output 3 n

private theorem recombine {Ω : Type} [Fintype Ω] (v : Index)
    (F : Fin 3 → Ω → ℝ) (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, v.size (F i)^2*c i) ≤ lp (v.a/2) (fun u ↦ ∑ i, c i*(F i u)^2) := by
  simp only [v.size_two]
  rcases v.a_le.eq_or_lt with he|hl
  · simp only [he, lp, div_self (by norm_num : (2:ℝ) ≠ 0), inv_one, rpow_one, sum_mul]
    rw [sum_comm]
    apply le_of_eq
    apply sum_congr rfl
    intro u _
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact reverse_minkowski (half_pos v.a_pos) (by linarith)
    (fun i u ↦ (F i u)^2) (fun _ _ ↦ sq_nonneg _) c hc

namespace Sample

variable {v : Index} {s : Sample} {n : ℕ}

/-- The complex evaluations at the conjugate pair split into two real rows. -/
theorem rows (h : s.Bounded v) (f : Sums (n+1) → ℝ) :
    (1-s.beta)*v.size (fun u : Sums n ↦ total (fun k ↦ f (Fin.cons k u)))^2 +
    s.beta*(v.size (fun u : Sums n ↦ s.re (fun k ↦ f (Fin.cons k u)))^2 +
      v.size (fun u : Sums n ↦ s.im (fun k ↦ f (Fin.cons k u)))^2) ≤
      v.bound^2*v.size f^2 := by
  let G (u : Sums n) (k : Fin 4) := f (Fin.cons k u)
  let F : Fin 3 → Sums n → ℝ := ![fun u ↦ total (G u), fun u ↦ s.re (G u), fun u ↦ s.im (G u)]
  let c : Fin 3 → ℝ := ![1-s.beta, s.beta, s.beta]
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    fin_cases i <;> norm_num [c, s.nonneg, s.le]
  have he : lp (v.a/2) (fun u ↦ v.size (G u)^2) = v.size f^2 := by
    rw [v.size_two f]
    simp only [lp, AdderSquare.sq_power, abs_of_nonneg (v.size_nonneg _), v.size_power]
    rw [sum_cons (fun x : Sums (n+1) ↦ |f x| ^ v.a), sum_comm]
  have ht : lp (v.a/2) (fun u ↦ s.energy (G u)) ≤
      lp (v.a/2) (fun u ↦ v.bound^2*v.size (G u)^2) := by
    have := v.a_pos
    exact rpow_le_rpow (sum_nonneg (fun _ _ ↦ rpow_nonneg (s.energy_nonneg _) _))
      (sum_le_sum (fun u _ ↦ rpow_le_rpow (s.energy_nonneg _) (h (G u)) (by positivity)))
      (by positivity)
  rw [lp_scale (half_pos v.a_pos) (fun _ ↦ sq_nonneg _) (sq_nonneg _), he] at ht
  have hr := recombine v F c hc
  have hp (u) : (∑ i, c i*(F i u)^2) = s.energy (G u) := by
    norm_num [Fin.sum_univ_succ, F, c, energy]
    ring
  simp only [hp] at hr
  refine le_trans ?_ (hr.trans ht)
  norm_num [Fin.sum_univ_succ, F, c, G]
  exact le_of_eq (by ring)

end Sample

end TruthMines.Results.AdderCube
