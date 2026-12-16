import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A sum of m products of quadratic forms gives a quadratic map to
a nondegenerate symmetric space of dimension 2m. -/

open Finset Module LinearMap

namespace TruthMines.BorderStrength

noncomputable section

abbrev Hyper (B K : Type) := (B → K) × (B → K)

variable {B K : Type} [Field K] [Fintype B]

def pair (B K : Type) [Field K] [Fintype B] : LinearMap.BilinForm K (Hyper B K) :=
  LinearMap.mk₂ K (fun (a b : Hyper B K) => ∑ i, (a.1 i * b.2 i + a.2 i * b.1 i))
    (by intros; simp [add_mul,sum_add_distrib,add_add_add_comm])
    (by intros; simp [mul_sum,mul_add,mul_assoc])
    (by intros; simp [mul_add,sum_add_distrib,add_add_add_comm])
    (by intros; simp [mul_sum,mul_add,mul_left_comm])

theorem symm (u v : Hyper B K) : pair B K u v = pair B K v u := by
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,mul_comm (u.2 i),add_comm]

theorem nondegenerate (B K : Type) [Field K] [Fintype B] : (pair B K).Nondegenerate := by
  classical
  have h (u : Hyper B K) (hu : ∀ v, pair B K u v = 0) : u = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [pair,Pi.single_apply] using hu (0,Pi.single i 1)
    · simpa [pair,Pi.single_apply] using hu (Pi.single i 1,0)
  exact ⟨h,fun v hv => h v fun u => (symm _ _).trans (hv u)⟩

theorem dimension (B K : Type) [Field K] [Fintype B] :
    finrank K (Hyper B K) = 2 * Fintype.card B := by
  rw [finrank_prod,finrank_pi,two_mul]

theorem orthogonal_bound (W Z : Submodule K (Hyper B K))
    (h : ∀ w ∈ W, ∀ z ∈ Z, pair B K w z = 0) :
    finrank K W + finrank K Z ≤ 2 * Fintype.card B := by
  have he : Z ≤ (pair B K).orthogonal W :=
    fun z hz => LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw => h w hw z hz
  have hh := Submodule.finrank_mono he
  rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate B K),dimension] at hh
  have hw := W.finrank_le
  rw [dimension] at hw
  omega

end
end TruthMines.BorderStrength
