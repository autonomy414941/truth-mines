module

public import TruthMines.Results.MorreyFlatRowSupport.Completion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Every genuine binary splitting tree preserves its matrix and determinant
moments exactly. The algebra is also used at each constructive merger. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

namespace AtomicMass

@[simp] theorem mass_single (A : Mat₂) (u : ℝ) :
    mass (Finsupp.single A u) = u := by
  classical
  exact Finsupp.sum_single_index (h := fun (_ : Mat₂) (x : ℝ) => x) rfl

@[simp] theorem moment_single (A : Mat₂) (u : ℝ) :
    moment (Finsupp.single A u) = u • A := by
  classical
  exact Finsupp.sum_single_index (h := fun X (x : ℝ) => x • X) (zero_smul _ _)

@[simp] theorem detMoment_single (A : Mat₂) (u : ℝ) :
    detMoment (Finsupp.single A u) = u * A.det := by
  classical
  exact Finsupp.sum_single_index (h := fun (X : Mat₂) (x : ℝ) => x * X.det) (zero_mul _)

@[simp] theorem mass_add (μ ν : AtomicMass) : (μ + ν).mass = μ.mass + ν.mass :=
  Finsupp.sum_add_index' (h := fun (_ : Mat₂) (x : ℝ) => x) (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] theorem moment_add (μ ν : AtomicMass) : (μ + ν).moment = μ.moment + ν.moment :=
  Finsupp.sum_add_index' (h := fun (X : Mat₂) (x : ℝ) => x • X) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

@[simp] theorem detMoment_add (μ ν : AtomicMass) :
    (μ + ν).detMoment = μ.detMoment + ν.detMoment :=
  Finsupp.sum_add_index' (h := fun (X : Mat₂) (x : ℝ) => x * X.det) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

end AtomicMass

/-- The quadratic polarization identity underlying ordinary planar minors. -/
theorem det_weighted_sum (A B : Mat₂) (u v : ℝ) :
    (u • A + v • B).det =
      (u+v) * (u*A.det + v*B.det) - u*v*(A-B).det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

/-- A barycentre of a singular pair preserves the determinant moment. -/
theorem det_barycentre_of_rank_one {A B C : Mat₂} {u v : ℝ}
    (huv : 0 < u+v) (hAB : (A-B).det = 0)
    (hC : (u+v) • C = u • A + v • B) :
    (u+v)*C.det = u*A.det + v*B.det := by
  have h := congrArg Matrix.det hC
  rw [det_weighted_sum, hAB] at h
  have hs : ((u+v) • C).det = (u+v) * ((u+v) * C.det) := by
    simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hs, mul_zero, sub_zero] at h
  exact mul_left_cancel₀ (ne_of_gt huv) h

namespace FiniteLaminate

theorem weight_pos {S : Set Mat₂} {m : ℝ} {A : Mat₂} {μ : AtomicMass}
    (h : FiniteLaminate S m A μ) : 0 < m := by
  induction h with
  | leaf _ _ _ hw => exact hw
  | join _ _ _ _ _ ih jh => exact add_pos ih jh

/-- All three moments, including the null Lagrangian, are certified by the tree. -/
theorem moments {S : Set Mat₂} {m : ℝ} {A : Mat₂} {μ : AtomicMass}
    (h : FiniteLaminate S m A μ) :
    μ.mass = m ∧ μ.moment = m • A ∧ μ.detMoment = m * A.det := by
  induction h with
  | leaf => simp
  | join hl hr hdet _ hC ih jh =>
    rcases ih with ⟨i₁,i₂,i₃⟩
    rcases jh with ⟨j₁,j₂,j₃⟩
    simp only [AtomicMass.mass_add, AtomicMass.moment_add, AtomicMass.detMoment_add,
      i₁, i₂, i₃, j₁, j₂, j₃, true_and]
    exact ⟨hC.symm, (det_barycentre_of_rank_one (add_pos hl.weight_pos hr.weight_pos)
      hdet hC).symm⟩

end FiniteLaminate
end TruthMines.Results.MorreyFlatRowSupport
end
