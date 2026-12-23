module

public import TruthMines.OddRamifiedKugaSatake.HodgeEntries

/-!
# Finite rational intertwiners on both sides of a real comparison

The coefficient decomposition is uniform in the rational Clifford
input. A single rational linear functional sending 1 to 1 yields a
split family in the opposite direction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {G : even (realForm q) ≃ₐ[ℝ] even (realForm r)}

namespace Matches

/-- A real isomorphism with simultaneous matching is a finite real linear
combination of rational weight-one Hodge maps. -/
theorem expansion [FiniteDimensional ℚ V] (h : Matches P T G) :
    ∃ S : Finset I, ∀ c : even q,
      ∑ j ∈ S, basis j • realize r ((h.hom (basis.coord j) 1).rational c) =
        G (realize q c) := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  let L := ((scalarEquiv r).symm.toLinearMap.restrictScalars ℚ).comp
    ((G.toLinearMap.restrictScalars ℚ).comp (realize q).toLinearMap)
  obtain ⟨S, hS⟩ := finite_expansion L
  refine ⟨S, fun c => ?_⟩
  have e := congrArg (scalarEquiv r) (hS c)
  rw [map_sum] at e
  simp only [map_smul, scalar_inc] at e
  simp only [hom_apply, one_smul]
  change ∑ j ∈ S, basis j • realize r (cut (basis.coord j) (L c)) = _
  rw [e]
  exact (scalarEquiv r).apply_symm_apply _

theorem split [FiniteDimensional ℚ V] (h : Matches P T G) :
    ∃ S : Finset I, ∃ F : I → HodgeHom P T, ∃ L : I → HodgeHom T P,
      ∀ c, ∑ i ∈ S, (L i).rational ((F i).rational c) = c := by
  obtain ⟨S, hS⟩ := h.expansion
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨S, fun j => h.hom (basis.coord j) 1, fun j => h.symm.hom ψ (basis j), fun c => ?_⟩
  have he := congrArg (project q ψ) (congrArg G.symm (hS c))
  rw [AlgEquiv.symm_apply_apply, project_realize, hψ, one_smul, map_sum, map_sum] at he
  simp only [map_smul] at he
  exact he

end Matches

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
