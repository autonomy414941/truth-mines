module

public import TruthMines.KugaSatakeContractions.Inverse

/-!
# Real expansion in rational Hodge maps

After any real right multiplication, every coefficient of the matching
Clifford isomorphism still intertwines the rational equations for the
complex structures. The expansion works for all inputs at once.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {G : even (realForm q) ≃ₐ[ℝ] even (realForm r)}

/-- Take a coefficient after an arbitrary real right multiplication. -/
def corrected (G : even (realForm q) ≃ₐ[ℝ] even (realForm r)) (ψ : Coeff)
    (z : even (realForm q)) : even q →ₗ[ℚ] even r :=
  (project r ψ).comp (((G.toLinearMap.comp
    (LinearMap.mulRight ℝ z)).restrictScalars ℚ).comp (realize q).toLinearMap)

theorem corrected_apply (ψ : Coeff) (z : even (realForm q)) (c : even q) :
    corrected G ψ z c = project r ψ (G (realize q c * z)) := rfl

theorem Matches.corrected_commutes (h : Matches P T G) (ψ : Coeff)
    (z : even (realForm q)) : Commutes P T (corrected G ψ z) := by
  intro φ c
  rw [corrected_apply, corrected_apply, map_mul (realize q), mul_assoc, map_mul G, h φ,
    project_left]

def Matches.afterRight (h : Matches P T G) (ψ : Coeff)
    (z : even (realForm q)) : HodgeHom P T := (h.corrected_commutes ψ z).hodge

/-- Real expansion for a right translate of the comparison isomorphism. -/
theorem Matches.expansion [FiniteDimensional ℚ V] (h : Matches P T G)
    (z : even (realForm q)) :
    ∃ s : Finset I, ∃ u : I → HodgeHom P T,
      ∑ j ∈ s, basis j • (u j).realMap = G.toLinearMap.comp (LinearMap.mulRight ℝ z) := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  let A := G.toLinearMap.comp (LinearMap.mulRight ℝ z)
  let L := ((scalarEquiv r).symm.toLinearMap.restrictScalars ℚ).comp
    ((A.restrictScalars ℚ).comp (realize q).toLinearMap)
  obtain ⟨s, hs⟩ := finite_expansion L
  let u := fun j => h.afterRight (basis.coord j) z
  refine ⟨s, u, LinearMap.ext fun x => ?_⟩
  have hp (c : even q) :
      (∑ j ∈ s, basis j • (u j).realMap) (realize q c) = A (realize q c) := by
    have he := congrArg (scalarEquiv r) (hs c)
    rw [map_sum] at he
    simp only [map_smul, scalar_inc] at he
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, HodgeHom.agrees]
    change ∑ j ∈ s, basis j • realize r (project r (basis.coord j)
      (G (realize q c * z))) = _
    change ∑ j ∈ s, basis j • realize r (cut (basis.coord j) (L c)) = _
    rw [he]
    exact (scalarEquiv r).apply_symm_apply _
  change (∑ j ∈ s, basis j • (u j).realMap) x = A x
  induction x using induction_even with
  | pure t c => rw [map_smul, map_smul, hp]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Descent

end KS

end TruthMines.KugaSatakeContractions
