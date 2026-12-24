module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Uniform
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.AlgebraicGraph
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Complex coordinates for the weight-one space

We use the cohomological convention. The even Clifford module
is weight-one cohomology. The tangent space of its torus is the
real dual, with transposed complex structure.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Graph Module
open scoped TensorProduct

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem finite_even (q : QuadraticForm ℚ V) [FiniteDimensional ℚ V] :
    FiniteDimensional ℚ (H q) := by
  let b := (finBasis ℚ V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm
  have : Module.Finite ℚ (CliffordAlgebra q) := Module.Finite.of_basis b
  exact Module.Finite.of_injective (CliffordAlgebra.even q).val.toLinearMap Subtype.val_injective

abbrev Tangent (X : Type) [AddCommGroup X] [Module ℚ X] :=
  Dual ℝ (ℝ ⊗[ℚ] X)

theorem complex_coordinates {W : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (J : Module.End ℝ W) (h : ∀ v, J (J v) = -v) :
    ∃ (n : ℕ) (e : W ≃ₗ[ℝ] Chart n), ∀ v, e (J v) = Complex.I • e v := by
  have hh : J * J = -1 := LinearMap.ext h
  let i := Complex.liftAux J hh
  let : Module ℂ W := Module.compHom W i.toRingHom
  have : IsScalarTower ℝ ℂ W := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change i (algebraMap ℝ ℂ r) v = _
    rw [i.commutes]
    rfl
  have : Module.Finite ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  let e := (finBasis ℂ W).equivFun
  refine ⟨_,e.restrictScalars ℝ,fun v => ?_⟩
  change e (J v) = Complex.I • e v
  have he : Complex.I • v = J v := congrArg (fun u : Module.End ℝ W => u v)
    (Complex.liftAux_apply_I J hh)
  rw [← he, map_smul]

structure Frame (X : Type) [AddCommGroup X] [Module ℚ X] (J : Module.End ℝ (ℝ ⊗[ℚ] X)) where
  rank : ℕ
  basis : Module.Basis (Fin rank) ℚ X
  dim : ℕ
  chart : Tangent X ≃ₗ[ℝ] Chart dim
  mul_I : ∀ v, chart (J.dualMap v) = Complex.I • chart v

variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)}

theorem frame_exists {m : ℕ} (b : Module.Basis (Fin m) ℚ X)
    (h : ∀ v, J (J v) = -v) : Nonempty (Frame X J) := by
  have : FiniteDimensional ℝ (ℝ ⊗[ℚ] X) := Module.Finite.of_basis (b.baseChange ℝ)
  have hh (v : Tangent X) : J.dualMap (J.dualMap v) = -v := by
    apply LinearMap.ext
    intro u
    change v (J (J u)) = -(v u)
    rw [h,map_neg]
  obtain ⟨n,e,he⟩ := complex_coordinates _ hh
  exact ⟨⟨m,b,n,e,he⟩⟩

theorem UnitPlane.frame {q : QuadraticForm ℚ V} [FiniteDimensional ℚ V]
    {x y : ℝ ⊗[ℚ] V} (h : UnitPlane q x y) :
    Nonempty (Frame (H q) (rotation q x y)) := by
  have := finite_even q
  exact frame_exists (finBasis ℚ (H q)) h.complex_structure

end KS

end

end TruthMines.MixedRamification
