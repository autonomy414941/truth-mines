module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.MovingPeriod

/-!
# The curvature condition modulo the small ideal

A solution modulo J admits a homogeneous error representative.
It suffices to project the residual curvature to degree two. The
argument needs only stability of the moving subspace under this
projection.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Pair

open TensorProduct DirectSum

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {m J : Ideal B} {P : Pair K R} {x : B ⊗[K] R}

namespace MovingIdeal

/-- The Maurer–Cartan equation in the moving quotient, modulo J. -/
def SolutionMod (M : P.MovingIdeal J) (m : Ideal B) (x : B ⊗[K] R) : Prop :=
  x ∈ coefficients m (P.degree 1) ∧
    curvature P x ∈ M.sub ⊔ coefficients J (⊤ : Submodule K R)

variable {M : P.MovingIdeal J}

theorem SolutionMod.error (hx : M.SolutionMod m x) (hs : Small m J)
    (hp : ∀ y ∈ M.sub, (GradedAlgebra.proj P.degree 2).lTensor B y ∈ M.sub) :
    ∃ z, M.Error m x z := by
  let f := GradedAlgebra.proj P.degree 2
  have hc : curvature P x ∈ coefficients (⊤ : Ideal B) (P.degree 2) :=
    Submodule.add_mem _ (coefficients.tmul Submodule.mem_top P.curvature)
      (coefficients.mono le_top le_rfl (P.defect_degree hx.1))
  have e : f.lTensor B (curvature P x) = curvature P x := by
    refine coefficients.induction (p := fun a => f.lTensor B a = a) hc ?_ ?_
    · intro b _ r hr
      rw [LinearMap.lTensor_tmul]
      unfold f
      rw [GradedAlgebra.proj_apply, decompose_of_mem_same _ hr]
    · intro a b ha hb
      rw [map_add,ha,hb]
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx.2
  refine ⟨f.lTensor B z,hs,hx.1,coefficients.map_mem f
    (fun r _ => (decompose P.degree r 2).property) hz,?_⟩
  rw [← e, ← he, map_add, add_sub_cancel_right]
  exact hp _ hy

theorem Error.solutionMod {z : B ⊗[K] R} (h : M.Error m x z) : M.SolutionMod m x :=
  ⟨h.point,Submodule.mem_sup.mpr ⟨_,h.residual,_,coefficients.mono le_rfl le_top h.degree,
    sub_add_cancel _ _⟩⟩

end MovingIdeal
end TruthMines.Core.Geometry.Hodge.Semiregularity.Pair
