module

public import TruthMines.OddTrace.Field
public import TruthMines.OddTrace.Action
public import TruthMines.OddTrace.Gram

/-!
# The identical quadratic-field multiplier on forms

The field element used for the arithmetic change of trace form is
identified with the scalar of the transpose product on Kähler
two-forms. The rational quotient correction is killed by evaluation.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Characters

variable {k : Type*} [Field k] [CharZero k] {g σ τ ζ : k}

def place (h : IsPrimitiveRoot ζ 5) : E ℚ →ₐ[ℚ] k :=
  QuadraticAlgebra.lift ⟨2*alpha ζ+1,by
    simp [Algebra.smul_def,← sq,real_quadratic h]⟩

theorem multiplier_at (h : IsPrimitiveRoot ζ 5) :
    place h (multiplier ℚ) = 2-alpha ζ := by
  change (5/2 : ℚ) • (1 : k) + (-1/2 : ℚ) • (2*alpha ζ+1) = _
  simp [Algebra.smul_def]
  ring

theorem evaluation_hyper (s : k) (x : Cycles g σ) : evaluation g σ s (hyper g σ x) = 0 := by
  have e : (evaluation g σ s).comp (hyper g σ) = 0 := by
    apply Finsupp.lhom_ext
    intro y b
    rw [show Finsupp.single y b = b • pt y by simp [pt,Finsupp.smul_single],
      map_smul,LinearMap.comp_apply]
    simp [hyper,twoForm_reverse]
  exact LinearMap.congr_fun e x

variable [IsAlgClosed k] (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem transpose_multiplier (he : σ = -τ) (s : k) (x : Surface g σ) :
    evaluation g σ s (link h g ht hs (-2) (link h g hs ht 2 (pt x))) =
      place h (multiplier ℚ) • twoForm s x := by
  rw [second_gram h hs ht he,map_add,map_sub,map_nsmul,evaluation_hyper,add_zero,
    adjacent_form,evaluation_pt,multiplier_at,sub_smul]
  simp [two_smul]

theorem action_ne (he : σ = -τ) (s : k) (x : Surface g σ) (hx : twoForm s x ≠ 0) :
    link h g hs ht 2 (pt x) ≠ 0 := by
  intro e
  have eq := transpose_multiplier h hs ht he s x
  have hv : multiplier ℚ ≠ 0 := by
    intro hz
    have h₀ := congrArg QuadraticAlgebra.re hz
    norm_num [multiplier] at h₀
  rw [e,map_zero,map_zero] at eq
  have ht' : place h (multiplier ℚ) ≠ 0 := fun em =>
    hv ((place h).injective (em.trans (map_zero _).symm))
  exact smul_ne_zero ht' hx eq.symm

end Twist

end

end TruthMines.OddTrace
