module

public import TruthMines.OddRamifiedKugaSatake.FiniteDescent
public import TruthMines.OddRamifiedKugaSatake.MovingSquare
public import TruthMines.OddRamifiedKugaSatake.SingleTensor

/-!
# Matching the tensor without changing its vector input

The vector input stays fixed under every rational weight-one
pre- and post-composition. A real isometry supplies a family of
such expressions, one for each coefficient of the transported
tensor. The right auxiliary correction can be entirely real.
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

/-- Take a coefficient after an arbitrary real right multiplication. -/
def corrected (G : even (realForm q) ≃ₐ[ℝ] even (realForm r)) (ψ : Coeff) (t : ℝ)
    (z : even (realForm q)) : even q →ₗ[ℚ] even r :=
  (project r ψ).comp ((((t • G.toLinearMap).comp
    (LinearMap.mulRight ℝ z)).restrictScalars ℚ).comp (realize q).toLinearMap)

theorem corrected_apply (ψ : Coeff) (t : ℝ) (z : even (realForm q)) (c : even q) :
    corrected G ψ t z c = project r ψ (t • G (realize q c * z)) := rfl

theorem Matches.corrected_commutes (h : Matches P T G) (ψ : Coeff) (t : ℝ)
    (z : even (realForm q)) : Commutes P T (corrected G ψ t z) := by
  intro φ c
  rw [corrected_apply, corrected_apply, map_mul (realize q), mul_assoc, map_mul G, h φ,
    ← mul_smul_comm, project_left]

def Matches.afterRight (h : Matches P T G) (ψ : Coeff) (t : ℝ)
    (z : even (realForm q)) : HodgeHom P T := (h.corrected_commutes ψ t z).hodge

/-- The span of a single prescribed tensor under rational Hodge
morphisms on the weight-one factors only. -/
def fixed (P : Frame (realForm q)) (T : Frame (realForm r)) (d : V) :
    Submodule ℚ (V → even q → even q) :=
  Submodule.span ℚ {k | ∃ F : HodgeHom P T, ∃ L : HodgeHom T P,
    k = F.via L d LinearMap.id}

theorem fixed_term (h : Matches P T G) (ψ : Coeff) (a : ℝ)
    (z : even (realForm r)) (d : V) (F : HodgeHom P T) :
    (fun x c => project q ψ (G.symm
      (Spin.kappa (realForm r) (inc d) (inc x) (a • realize r (F.rational c)) * z))) ∈
      fixed P T d := by
  apply Submodule.subset_span
  refine ⟨F, h.symm.afterRight ψ a z, ?_⟩
  funext x c
  rw [map_smul, smul_mul_assoc, map_smul, ← realize_kappa]
  rfl

theorem real_auxiliary [FiniteDimensional ℚ V] (h : Matches P T G)
    (ψ : Coeff) (z : even (realForm r)) (d : V) :
    (fun x c => project q ψ (G.symm
      (Spin.kappa (realForm r) (inc d) (inc x) (G (realize q c)) * z))) ∈ fixed P T d := by
  obtain ⟨S, he⟩ := h.expansion
  have ha := Submodule.sum_mem (fixed P T d) (t := S)
    (fun j _ => fixed_term h ψ (basis j) z d (h.hom (basis.coord j) 1))
  convert ha using 1
  funext x c
  rw [← he c, map_sum, Finset.sum_mul, map_sum, map_sum]
  simp only [Finset.sum_apply]

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
