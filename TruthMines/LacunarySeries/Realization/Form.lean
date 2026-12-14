module

public import TruthMines.LacunarySeries.Profile

/-!
# Prescribing a multiaffine relation

Index monomials by subsets of the variables. When a single variable
increases by a new digit, the change in the form is exactly the digit
multiplied by a slope independent of that variable.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every variable occurs in a monomial of positive weight. -/
def Essential (c : Finset ι → ℕ) : Prop := ∀ i, ∃ s, i ∈ s ∧ 0 < c s

variable {R S : Type} [CommSemiring R] [CommSemiring S]

def form (c : Finset ι → ℕ) (x : ι → R) : R :=
  ∑ s, c s * ∏ j ∈ s, x j

def slope (c : Finset ι → ℕ) (i : ι) (x : ι → R) : R :=
  ∑ s, if i ∈ s then c s * ∏ j ∈ s.erase i, x j else 0

def bump (x : ι → R) (i : ι) (t : R) (j : ι) : R := x j + if i = j then t else 0

theorem form_bump (c : Finset ι → ℕ) (x : ι → R) (i : ι) (t : R) :
    form c (bump x i t) = form c x + slope c i x * t := by
  unfold form slope
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hi : i ∈ s
  · have he : ∏ j ∈ s.erase i, bump x i t j = ∏ j ∈ s.erase i, x j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [bump, (Finset.mem_erase.mp hj).1.symm]
    rw [ite_eq_left hi, ← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s x hi, he]
    simp only [bump, ite_true]
    ring
  · rw [ite_eq_right hi,zero_mul,add_zero]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp [bump, show i ≠ j by rintro rfl; contradiction]

omit [DecidableEq ι] in
theorem map_form (f : R →+* S) (c : Finset ι → ℕ) (x : ι → R) :
    f (form c x) = form c (fun j => f (x j)) := by
  simp [form,map_prod]

theorem map_slope (f : R →+* S) (c : Finset ι → ℕ) (i : ι) (x : ι → R) :
    f (slope c i x) = slope c i (fun j => f (x j)) := by
  simp [slope,map_prod,apply_ite f]

theorem slope_ge_one {c : Finset ι → ℕ} (hc : Essential c)
    {x : ι → ℝ} (hx : ∀ i, 1 ≤ x i) (i : ι) : 1 ≤ slope c i x := by
  obtain ⟨s,hi,hs⟩ := hc i
  have hp (s : Finset ι) : 1 ≤ ∏ j ∈ s.erase i, x j :=
    Finset.one_le_prod₀ (fun j _ => hx j)
  unfold slope
  refine le_trans ?_ (Finset.single_le_sum (f := fun s : Finset ι =>
    if i ∈ s then (c s : ℝ) * ∏ j ∈ s.erase i, x j else 0) ?_ (Finset.mem_univ s))
  · rw [ite_eq_left hi]
    exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hs) (hp s)
  · intro j _
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hp j))
    · exact le_rfl

end TruthMines.LacunarySeries.Realization
