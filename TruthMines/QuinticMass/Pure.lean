module

public import TruthMines.QuinticMass.Slots

/-!
# Type (2,2) in real period coordinates
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge
open scoped ComplexConjugate
open Module

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]


/-- The real infinitesimal Hodge circle action on four arguments. -/
def Pure (w : Cov V) : Prop :=
  ∀ x y z t, val4 w (Complex.I • x) y z t + val4 w x (Complex.I • y) z t +
    val4 w x y (Complex.I • z) t + val4 w x y z (Complex.I • t) = 0

variable {w : Cov V}

theorem pure_of_kernel (h : TorusHodge.K w = 0) : Pure w := by
  intro x y z t
  have e0 : Function.update ![x,y,z,t] (0 : Fin 4) (Complex.I • x) =
      ![Complex.I • x,y,z,t] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have e1 : Function.update ![x,y,z,t] (1 : Fin 4) (Complex.I • y) =
      ![x,Complex.I • y,z,t] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have e2 : Function.update ![x,y,z,t] (2 : Fin 4) (Complex.I • z) =
      ![x,y,Complex.I • z,t] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have e3 : Function.update ![x,y,z,t] (3 : Fin 4) (Complex.I • t) =
      ![x,y,z,Complex.I • t] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have e := congrArg (fun u : Cov V => u ![x,y,z,t]) h
  change TorusHodge.K w ![x,y,z,t] = 0 at e
  rw [TorusHodge.K_apply] at e
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at e
  simp only [TorusHodge.Slots.J_apply] at e
  change w (Function.update ![x,y,z,t] (0 : Fin 4) (Complex.I • x)) +
    (w (Function.update ![x,y,z,t] (1 : Fin 4) (Complex.I • y)) +
    (w (Function.update ![x,y,z,t] (2 : Fin 4) (Complex.I • z)) +
    w (Function.update ![x,y,z,t] (3 : Fin 4) (Complex.I • t)))) = 0 at e
  rw [e0,e1,e2,e3] at e
  simpa only [val4,Complex.add_re,Complex.zero_re,add_assoc] using congrArg Complex.re e

variable [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

theorem pure_of_class {q : TorusDeRhamCohomology L 4} (h : q ∈ torusPureClasses L 2) :
    Pure ((torusDeRhamEquiv L 4).symm q) := by
  apply pure_of_kernel
  have e := (torusDeRham_type_iff_constant L (2 : Fin 5) q).mp h
  have hz : TorusHodge.Spectral.weight 4 ((2 : Fin 5).val) = 0 := by
    norm_num [TorusHodge.Spectral.weight]
  rw [hz] at e
  refine e.trans ?_
  ext v
  change (0 : ℂ) * _ = (0 : ℂ)
  exact zero_mul _

end

end TruthMines.QuinticMass
