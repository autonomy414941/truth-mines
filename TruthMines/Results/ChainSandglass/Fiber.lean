module

public import TruthMines.Results.ChainSandglass.Projection

/-!
# Grouping a product partition function by one letter

The other coordinates are arbitrary nonnegative weights. The
coefficients of the linear expansion at one coordinate do not
depend on the weight selected there.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical

variable {I : Type*} [Fintype I] {d : I → ℕ}

abbrev Weights (d : I → ℕ) := ∀ i, Letter (d i) → ℝ

def mass (F : Finset (Box d)) (w : Weights d) :=
  ∑ a ∈ F, ∏ i, w i (a i)

def fiber (F : Finset (Box d)) (w : Weights d) (i : I) (x : Letter (d i)) :=
  ∑ a ∈ F with a i = x, ∏ j ∈ univ.erase i, w j (a j)

variable {F : Finset (Box d)} {w : Weights d} {i : I}

theorem fiber_nonneg (hw : ∀ j x, 0 ≤ w j x) (x : Letter (d i)) :
    0 ≤ fiber F w i x :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun j _ ↦ hw j _

theorem fiber_eq (v : Weights d) (he : ∀ j, j ≠ i → v j = w j) :
    ∑ x, v i x * fiber F w i x = mass F v := by
  unfold fiber mass
  simp_rw [mul_sum]
  rw [← sum_fiberwise F (fun a ↦ a i) (fun a ↦ ∏ j, v j (a j))]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun a ha ↦ ?_
  rw [← (mem_filter.mp ha).2,← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [he j (mem_erase.mp hj).1]

theorem fiber_total (hu : ∀ x, w i x = 1) : ∑ x, fiber F w i x = mass F w := by
  simpa only [hu,one_mul] using
    (fiber_eq (F := F) (w := w) (i := i) w (fun _ _ ↦ rfl))


end TruthMines.ChainSandglass
