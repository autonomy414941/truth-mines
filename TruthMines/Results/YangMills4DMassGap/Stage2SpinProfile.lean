/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Stage2SpinCost
public import Mathlib.Data.Finset.Card

/-! # Finite integer-spin direct sums and exact equality case

Each summand has its genuine dimension and source quadratic index.
The same dimension factor multiplies both costs before adding over
the summands, so the resulting bound applies to every finite spin
multiplicity profile, including arbitrary copies of the trivial spin.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open scoped BigOperators Classical

def spinDimension (j : ℕ) : ℝ := 2*(j:ℝ)+1

def spinIndex (j : ℕ) : ℝ := spinDimension j*(j:ℝ)*((j:ℝ)+1)/3

/-- The index is exactly the one-quarter derivative of the actual
even Weyl character polynomial at the identity half-trace. -/
theorem spinIndex_eq_derivative (j : ℕ) :
    spinIndex j = ((Polynomial.Chebyshev.U ℝ ((2*j:ℕ):ℤ)).derivative.eval 1)/4 := by
  rw [Polynomial.Chebyshev.derivative_U_eval_one_eq_div]
  unfold spinIndex spinDimension
  push_cast
  ring

variable {ι : Type*} [Fintype ι]

/-- A finite multiplicity profile, with one entry for each direct
summand (allowing repeated spins). -/
def profileDimension (s : ι → ℕ) : ℝ := ∑ i, spinDimension (s i)

def profileIndex (s : ι → ℕ) : ℝ := ∑ i, spinIndex (s i)

def profileLoopCost (s : ι → ℕ) : ℝ :=
  (∑ i, spinDimension (s i)*spinLoopCost (s i))/profileDimension s

def profileVolumeCost (s : ι → ℕ) : ℝ :=
  (∑ i, spinDimension (s i)*spinVolumeCost (s i))/profileDimension s

theorem profileVolumeCost_eq_index (s : ι → ℕ) :
    profileVolumeCost s = 96*Real.pi^2*profileIndex s/(11*profileDimension s*2) := by
  unfold profileVolumeCost profileIndex spinVolumeCost spinIndex
  have he : (∑ i, spinDimension (s i)*(16*Real.pi^2/11*(s i : ℝ)*((s i : ℝ)+1))) =
      (48*Real.pi^2/11)*(∑ i, spinDimension (s i)*(s i : ℝ)*((s i : ℝ)+1)/3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

private theorem dimension_pos (j : ℕ) : 0<spinDimension j := by unfold spinDimension; positivity

private theorem profileDimension_pos (s : ι → ℕ) (hn : ∃ i, 0<s i) :
    0<profileDimension s := by
  obtain ⟨i,_⟩ := hn
  exact (dimension_pos (s i)).trans_le (Finset.single_le_sum
    (f:=fun i=>spinDimension (s i)) (fun j _=> (dimension_pos (s j)).le) (Finset.mem_univ i))

private theorem volume_nonneg (j : ℕ) : 0≤spinVolumeCost j := by unfold spinVolumeCost; positivity

theorem profileVolumeCost_pos (s : ι → ℕ) (hn : ∃ i, 0<s i) :
    0<profileVolumeCost s := by
  apply div_pos _ (profileDimension_pos s hn)
  obtain ⟨i,hi⟩ := hn
  have h : 0<spinVolumeCost (s i) := by unfold spinVolumeCost; positivity
  exact (mul_pos (dimension_pos _) h).trans_le (Finset.single_le_sum
    (f:=fun i=>spinDimension (s i)*spinVolumeCost (s i))
    (fun j _=>mul_nonneg (dimension_pos _).le (volume_nonneg _)) (Finset.mem_univ i))

private theorem spin_cost_le_scaled (j : ℕ) :
    spinLoopCost j ≤ spinRatioCeiling*spinVolumeCost j := by
  rw [spin_cost_factor]
  exact spinLoopCost_le j

/-- Exact direct-sum ratio; the denominator is positive by the
nontrivial-summand hypothesis. -/
theorem profile_ratio_bound (s : ι → ℕ) (hn : ∃ i, 0<s i) :
    profileLoopCost s/profileVolumeCost s ≤ spinRatioCeiling := by
  apply (div_le_iff₀ (profileVolumeCost_pos s hn)).2
  unfold profileLoopCost profileVolumeCost
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (profileDimension_pos s hn).le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ spinDimension (s i)*(spinRatioCeiling*spinVolumeCost (s i)) :=
      mul_le_mul_of_nonneg_left (spin_cost_le_scaled _) (dimension_pos _).le
    _ = _ := by ring

/-- Equality iff every summand is trivial or spin one. In particular,
among nontrivial irreducible summands the maximizing spin is unique;
multiple spin-one copies and trivial copies do not change the ratio. -/
theorem profile_ratio_eq_iff (s : ι → ℕ) (hn : ∃ i, 0<s i) :
    profileLoopCost s/profileVolumeCost s = spinRatioCeiling ↔
      ∀ i, s i=0 ∨ s i=1 := by
  have hp := profileDimension_pos s hn
  rw [div_eq_iff (profileVolumeCost_pos s hn).ne']
  unfold profileLoopCost profileVolumeCost
  rw [← mul_div_assoc,div_left_inj' hp.ne',Finset.mul_sum]
  constructor
  · intro he i
    by_contra! h
    have h2 : 2≤s i := by omega
    have hle (j : ι) : spinDimension (s j)*spinLoopCost (s j) ≤
        spinRatioCeiling*(spinDimension (s j)*spinVolumeCost (s j)) := by
      calc
        _ ≤ spinDimension (s j)*(spinRatioCeiling*spinVolumeCost (s j)) :=
          mul_le_mul_of_nonneg_left (spin_cost_le_scaled _) (dimension_pos _).le
        _ = _ := by ring
    have ht : spinDimension (s i)*spinLoopCost (s i) <
        spinRatioCeiling*(spinDimension (s i)*spinVolumeCost (s i)) := by
      rw [show spinRatioCeiling*(spinDimension (s i)*spinVolumeCost (s i))=
        spinDimension (s i)*(spinRatioCeiling*spinVolumeCost (s i)) by ring,spin_cost_factor]
      exact mul_lt_mul_of_pos_left (spinLoopCost_strict h2) (dimension_pos _)
    exact (Finset.sum_lt_sum (fun j _=>hle j) ⟨i,Finset.mem_univ _,ht⟩).ne he
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with hi|hi
    · simp [hi,spinLoopCost_zero,spinVolumeCost]
    · rw [hi,show spinRatioCeiling*(spinDimension 1*spinVolumeCost 1)=
        spinDimension 1*(spinRatioCeiling*spinVolumeCost 1) by ring,spin_cost_factor]
      ring

end TruthMines.Results.YangMills4DMassGap.Stage2
