/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverPeierls

/-! # Conditional chessboard--Peierls transfer to mixed orientations

The input is the actual one-orientation chessboard power inequality for
a specified measurable monopole event family. The probability is that
of the original measure, never of an independent polymer gas. A
geometric animal-count hypothesis is a separate combinatorial input.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open MeasureTheory Set
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Intersection of the specified actual event family. -/
def selectedEvents {I : Type*} (E : I → Set X) (s : Finset I) : Set X :=
  ⋂ i ∈ s, E i

omit [IsProbabilityMeasure μ] in
/-- Exponential bound from a one-orientation chessboard power inequality.
The all-cube event bound can use the true Wilson numerator floor and
partition lower bound. -/
theorem one_orientation_peierls {I : Type*} [Fintype I] [Nonempty I]
    (E : I → Set X) (c : ℝ)
    (hAll : μ.real (selectedEvents E Finset.univ) ≤
      Real.exp ((Fintype.card I : ℝ)*c))
    (hcb : ∀ s : Finset I,
      (μ.real (selectedEvents E s))^(Fintype.card I) ≤
        (μ.real (selectedEvents E Finset.univ))^s.card)
    (s : Finset I) :
    μ.real (selectedEvents E s) ≤ (Real.exp c)^s.card := by
  have hv : 0 < Fintype.card I := Fintype.card_pos
  have hp := (hcb s).trans
    (pow_le_pow_left₀ (measureReal_nonneg (μ:=μ) (s:=selectedEvents E Finset.univ)) hAll _)
  have hEq : (Real.exp ((Fintype.card I : ℝ)*c))^s.card =
      ((Real.exp c)^s.card)^(Fintype.card I) := by
    rw [Real.exp_nat_mul,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hEq] at hp
  exact le_of_pow_le_pow_left₀ hv.ne' (by positivity) hp

/-- Mixed orientations are controlled by the fourth-root loss, with no
factorization of monopole activities. The intersection is a true event
in the original probability space. -/
theorem mixed_orientation_peierls {I : Type*} (E : Fin 4 → I → Set X) (C : Fin 4 → Finset I)
    (c : ℝ) (h : ∀ o, μ.real (selectedEvents (E o) (C o)) ≤ (Real.exp c)^(C o).card) :
    μ.real (⋂ o : Fin 4, selectedEvents (E o) (C o)) ≤
      (Real.exp (c/4))^(∑ o : Fin 4, (C o).card) := by
  let P := μ.real (⋂ o : Fin 4, selectedEvents (E o) (C o))
  have hP : 0 ≤ P := measureReal_nonneg
  have hsub o : P ≤ μ.real (selectedEvents (E o) (C o)) :=
    measureReal_mono (iInter_subset _ o)
  have hp : P^4 ≤ (Real.exp c)^(∑ o : Fin 4, (C o).card) := by
    calc
      _ = ∏ _ : Fin 4, P := by simp
      _ ≤ ∏ o : Fin 4, (Real.exp c)^(C o).card :=
        Finset.prod_le_prod₀ (fun _ _ => hP) (fun o _ => (hsub o).trans (h o))
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  have he : (Real.exp (c/4))^4 = Real.exp c := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [← pow_mul,Nat.mul_comm,pow_mul,he]
  exact hp

/-- The original partition denominator controls the all-cube probability.
The local Haar-ball lower bound is a genuine explicit hypothesis. -/
theorem peierls_denominator_step {v : ℕ} {β κ d C Z prob : ℝ}
    (hZ : Real.exp (-(v:ℝ)*(2*d*Real.log β+C)) ≤ Z)
    (hprob : prob ≤ Real.exp (-(β*((v:ℝ)*κ/2))) / Z) :
    prob ≤ Real.exp ((v:ℝ)*(-β*κ/2+2*d*Real.log β+C)) := by
  have hz : 0 < Z := (Real.exp_pos _).trans_le hZ
  refine hprob.trans ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ).trans_eq ?_)
  rw [← Real.exp_sub]
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
/-- A finite Peierls union bound once the actual animals and their exact
count are supplied. No independence or Kotecký--Preiss hypothesis. -/
theorem peierls_animals {I : Type*} (E : I → Set X) (animals : Finset (Finset I))
    {z : ℝ} {n : ℕ} (N : ℝ)
    (hcard : (animals.card : ℝ) ≤ N)
    (hall : ∀ s ∈ animals, μ.real (selectedEvents E s) ≤ z^n)
    (hz : 0 ≤ z) :
    μ.real (⋃ s ∈ animals, selectedEvents E s) ≤ N*z^n := by
  refine (measureReal_biUnion_finset_le animals _).trans ?_
  refine (Finset.sum_le_sum hall).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hz _)

end TruthMines.Results.YangMills4DMassGap.CenterCover
