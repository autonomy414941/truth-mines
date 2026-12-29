/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BoundaryBudget
public import TruthMines.Results.TripleProductBasic.InteriorNorm
public import TruthMines.Results.TripleProductBasic.Count

/-!
# Absolute majorant wherever one frame is filled
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

@[expose] public def geometricCost (C t : ℝ) (j : Indices) : ℝ :=
  C * ∑ a ∈ pool j.1, t ^ a.val.1.length * t ^ j.2.natAbs

variable {v} {P : Parameters} {R t C : ℝ} {α : Satake} {W : Functions v}
  {ξ : Scale v} {s : Label} {n : ℤ} {f : Section v}

public lemma admissible_basic (v : FinPlace K) (A : Weights) : Admissible (basic v A) :=
  ⟨basic_support v A,basic_smooth v A,basic_spherical v A⟩

public lemma zeta_expense (hf : Admissible f) (t : Indices) :
    ‖zeta v ξ f P α W t‖ ≤ expenseAt v f P α W t := by
  rw [zeta,expenseAt,norm_mul,orbital_free _ _ _ hf.support hf.regular hf.radial,
    fiber_free _ hf.support hf.regular hf.radial]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  exact le_of_eq (by simp only [localWave,norm_mul,oscillator,phase_norm,mul_one])

public lemma expense_contraction (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v ξ α W)
    (hf : Admissible f) (hn : lower s ≤ n) :
    ∑ j ∈ packet s n, ‖zeta v ξ (project v f) P α W j‖ ≤
      ∑ j ∈ packet s n, expenseAt v f P α W j := by
  have hg : Admissible (project v f) := admissible_assemble v _
  apply (sum_le_sum (s := packet s n) fun j _ => zeta_expense hg j).trans
  rw [expense_packet hc hD hw hg hn,expense_packet hc hD hw hf hn]
  exact mul_le_mul_of_nonneg_left (contraction hf s) (norm_nonneg _)

public lemma raw_cost (A : Weights)
    (hc : P.cone (rootQ v)) (hR : 0 < R)
    (ht : 0 < t) (ht' : t < 1) (hb : Rate v P R t) (hC : 0 ≤ C)
    (he : ∀ (r : Raw) (p : ℤ) (A : Weights), r.anchor → r.point.dominant p →
      ‖weight v P α W r.point p‖ * r.expense v A ≤
        C * (P.budget v R r.point p * rootQ v ^ (-(size r.1.l : ℤ))))
    (hn : lower s ≤ n) (hw : ∃ x ∈ members s, upperBound x ≤ n)
    (j : Indices) (hj : j ∈ packet s n) :
    expenseAt v (basic v A) P α W j ≤ geometricCost C t j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  have hd := (active_frequency hx hn).2
  unfold expenseAt geometricCost
  simp only [atFrequency]
  apply (mul_le_mul_of_nonneg_left (norm_estimate v A x) (norm_nonneg _)).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro a ha
  have h := (mem_pool x a).mp ha
  subst x
  exact (he _ _ A a.property hd).trans (mul_le_mul_of_nonneg_left
    (boundary_budget hc hR ht ht' hb hn hw a.property (mem_members.mp hx).2) hC)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
