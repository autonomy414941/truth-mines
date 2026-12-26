module

public import TruthMines.Results.MorreyFlatRowSupport.TreeMoments
import Mathlib.Tactic.Ring

/-! The determinant obstruction is necessary even without the support-size
bound: corrections confined to the mean-row plane cannot fix a missing
determinant moment while preserving the barycentre. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Determinant, with its first row fixed, is linear in the variable matrix.
On its prescribed plane this is the actual determinant. -/
def rowDetLinear (b : Row) : Mat₂ →ₗ[ℝ] ℝ where
  toFun A := b 0 * A 1 1 - b 1 * A 1 0
  map_add' := by intro A B; simp only [Matrix.add_apply]; ring
  map_smul' := by intro t A; simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem rowDetLinear_agrees (b : Row) (A : Mat₂) (h : A 0 = b) :
    rowDetLinear b A = A.det := by
  subst b
  simp [rowDetLinear,Matrix.det_fin_two]

/-- A measure supported on the mean-first-row plane with that barycentre
satisfies the determinant moment condition by linearity. -/
theorem balance_flat_correction (A : Mat₂) (ν : AtomicMass)
    (hs : ∀ B ∈ ν.support, B 0 = A 0) (hm : ν.moment = ν.mass • A) :
    ν.detMoment = ν.mass * A.det := by
  classical
  have h : rowDetLinear (A 0) ν.moment = ν.detMoment := by
    unfold AtomicMass.moment AtomicMass.detMoment Finsupp.sum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro B hB
    rw [map_smul, rowDetLinear_agrees _ _ (hs B hB), smul_eq_mul]
  rw [hm,map_smul,rowDetLinear_agrees _ A rfl,smul_eq_mul] at h
  exact h.symm

/-- The necessity half of planar completion. -/
theorem balance_of_completed {S : Set Mat₂} {A : Mat₂} {μ ν : AtomicMass}
    (hs : ∀ B ∈ ν.support, B 0 = A 0) (hm : ν.moment = ν.mass • A)
    (h : FiniteLaminate S (μ.mass+ν.mass) A (μ+ν)) :
    μ.detMoment = μ.mass * A.det := by
  have he := h.moments.2.2
  rw [AtomicMass.detMoment_add, balance_flat_correction A ν hs hm, add_mul] at he
  exact add_right_cancel he

end TruthMines.Results.MorreyFlatRowSupport
end
