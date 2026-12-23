module

public import TruthMines.SevenMonodromy.Commutant
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Real multiplication by the field of discriminant twenty-one

The polynomial of the displayed integral endomorphism is irreducible.
The induced embedding of the quadratic field exhausts the entire
rational commutant of the cone generators.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

scoped instance irreducible_unit : Fact (∀ x : ℚ, x ^ 2 ≠ -1 + 5 * x) := by
  refine ⟨fun x e => norm_ne_zero x (-1) (Or.inr (by norm_num)) ?_⟩
  linarith only [e]

/-- The field with basis 1, u, where u = (5+√21)/2 in the distinguished embedding. -/
abbrev E := QuadraticAlgebra ℚ (-1) 5

def u : E := QuadraticAlgebra.omega

theorem u_relation : u * u = -1 + 5*u := by
  rw [u, QuadraticAlgebra.omega_mul_omega_eq_add]
  norm_num [Algebra.smul_def]

theorem unit_action (v : Six) :
    action unit v = ![-v 1, v 0 + 5*v 1, -v 3, v 2 + 5*v 3, -v 5, v 4 + 5*v 5] := by
  funext i
  fin_cases i <;> simp [action, scalar_apply, unit, Entries.read, mulVec,
    dotProduct, Fin.sum_univ_succ]

theorem unit_root :
    action unit * action unit =
      (-1 : ℚ) • (1 : Module.End ℚ Six) + (5 : ℚ) • action unit := by
  apply LinearMap.ext
  intro v
  funext i
  change action unit (action unit v) i = -1 * v i + 5 * action unit v i
  rw [unit_action, unit_action]
  fin_cases i <;> simp <;> ring

/-- The field acts through the same integral operator for all three forms. -/
def realMultiplication : E →ₐ[ℚ] Module.End ℚ Six :=
  QuadraticAlgebra.lift ⟨action unit, unit_root⟩

theorem rm_apply (z : E) : realMultiplication z = fieldMap z.re z.im := rfl

theorem rm_injective : Function.Injective realMultiplication := realMultiplication.injective

theorem endomorphism_field (f : Module.End ℚ Six) :
    Commutant f ↔ ∃! z : E, realMultiplication z = f := by
  constructor
  · intro h
    obtain ⟨x,y,e⟩ := (commutant_iff _).mp h
    exact ⟨⟨x,y⟩, e.symm, fun z hz => rm_injective (hz.trans e)⟩
  · rintro ⟨z,rfl,_⟩
    rw [rm_apply]
    exact fieldMap_commutant _ _

end

end TruthMines.SevenMonodromy
