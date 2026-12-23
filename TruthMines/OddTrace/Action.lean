module

public import TruthMines.OddTrace.Characters
public import TruthMines.OddTrace.Forms
public import TruthMines.OddTrace.Identity

/-!
# Exact action on the double-plane form

Linear extension of evaluation along a zero-cycle includes all
branches of the finite correspondence, with their multiplicities.
The same integral link used to form the transpose product carries
the double-plane form to the form on the opposite quotient.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover Characters

variable {k : Type*} [Field k] [CharZero k] {g σ τ ζ : k}

def evaluation (g σ s : k) : Cycles g σ →ₗ[ℤ] Forms k :=
  Finsupp.linearCombination ℤ (twoForm s)

@[simp] theorem evaluation_pt (s : k) (a : Surface g σ) :
    evaluation g σ s (pt a) = twoForm s a := by
  simp [evaluation,pt]

variable (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem step_forms (s : k) (a : Cover g) :
    twoForm s (project hs (step h 1 a)) =
      ((ζ^3*a.z^2 - σ*ζ^2*a.z)/a.w) • wedge a.z s ∧
    twoForm s (project hs (step h (-1) a)) =
      ((ζ^2*a.z^2 - σ*ζ^3*a.z)/a.w) • wedge a.z s := by
  unfold step
  rw [turn_form,turn_form]
  simp [reciprocal h]

variable [IsAlgClosed k]

theorem adjacent_form (s : k) (x : Surface g σ) :
    evaluation g σ s (adjacent h g hs (pt x)) = alpha ζ • twoForm s x := by
  obtain ⟨a,rfl⟩ := project_surjective hs x
  obtain ⟨h₁,h₂⟩ := step_forms h hs s a
  rw [adjacent,link_self,map_add,evaluation_pt,evaluation_pt,h₁,h₂,projection_form,
    ← add_smul,smul_smul]
  congr 1
  unfold alpha
  ring

theorem opposite_form (he : σ = -τ) (s : k) (x : Surface g σ) :
    evaluation g τ s (link h g hs ht 1 (pt x)) = beta ζ • twoForm s x := by
  obtain ⟨a,rfl⟩ := project_surjective hs x
  obtain ⟨h₁,h₂⟩ := step_forms h ht s a
  rw [link_cross h hs ht he,map_add,evaluation_pt,evaluation_pt,twoForm_reverse,h₁,h₂,
    projection_form,← sub_eq_add_neg,← sub_smul,smul_smul]
  congr 1
  unfold beta
  rw [he]
  ring

theorem transpose_form (he : σ = -τ) (s : k) (x : Surface g τ) :
    evaluation g σ s (link h g ht hs (-1) (pt x)) = -(beta ζ) • twoForm s x := by
  have e : τ = -σ := by rw [he,neg_neg]
  obtain ⟨a,rfl⟩ := project_surjective ht x
  obtain ⟨h₁,h₂⟩ := step_forms h hs s a
  rw [link_cross h ht hs e,map_add,evaluation_pt,evaluation_pt,twoForm_reverse,neg_neg,h₂,h₁,
    projection_form,← sub_eq_add_neg,← sub_smul,smul_smul]
  congr 1
  unfold beta
  rw [he]
  ring

end Twist

end

end TruthMines.OddTrace
