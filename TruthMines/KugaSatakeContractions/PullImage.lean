module

public import TruthMines.KugaSatakeContractions.SingleImage
public import TruthMines.KugaSatakeContractions.Pullback

/-!
# Transfer of the single trace description

The source and target weight-two spaces need not coincide.
Pull the target polarization back by the prescribed identification
and transport the calculated trace by an actual rational isometry.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- The image of the single contraction is exactly the prescribed
two-dimensional subspace of bilinear forms. -/
def Represents (U : even q ≃ₗ[ℚ] even r) (f : V ≃ₗ[ℚ] W) (A : Module.End ℚ V) : Prop :=
  ∀ e : V, e ≠ 0 → ∀ b : V → W → ℚ,
    (∃ d, r d ≠ 0 ∧ ∀ x y, single U e d x y = b x y) ↔
    ∃ a c : ℚ, ∀ x y, b x y = QuadraticMap.polar r (f (a • x + c • A x)) y

def transport (f : V ≃ₗ[ℚ] W) (U : even q ≃ₗ[ℚ] even (r.comp f.toLinearMap)) :
    even q ≃ₗ[ℚ] even r := U.trans (Spin.evenEquiv (pull r f)).toLinearEquiv

theorem trace_transport (f : V ≃ₗ[ℚ] W) (U : even q ≃ₗ[ℚ] even (r.comp f.toLinearMap))
    (e d x y : V) :
    single (transport f U) e (f d) x (f y) = single U e d x y := by
  let G := Spin.evenEquiv (pull r f)
  let L := U.conj (Spin.kappa q e x) * Spin.kappa (r.comp f.toLinearMap) d y
  have h : (transport f U).conj (Spin.kappa q e x) * Spin.kappa r (f d) (f y) =
      G.toLinearEquiv.conj L := by
    apply LinearMap.ext
    intro c
    have hc := Spin.natural (pull r f) d y (G.symm c)
    rw [Spin.evenEquiv_symm] at hc
    change G.symm (Spin.kappa r (f d) (f y) (G (G.symm c))) =
      Spin.kappa (r.comp f.toLinearMap) d y (G.symm c) at hc
    rw [G.apply_symm_apply] at hc
    change G (U (Spin.kappa q e x (U.symm (G.symm (Spin.kappa r (f d) (f y) c))))) =
      G (U (Spin.kappa q e x
        (U.symm (Spin.kappa (r.comp f.toLinearMap) d y (G.symm c)))))
    rw [hc]
  rw [single, h, LinearMap.trace_conj']
  rfl

theorem pull_polar (f : V ≃ₗ[ℚ] W) (r : QuadraticForm ℚ W) (x y : V) :
    QuadraticMap.polar (r.comp f.toLinearMap) x y = QuadraticMap.polar r (f x) (f y) := by
  change r (f (x + y)) - r (f x) - r (f y) = r (f x + f y) - r (f x) - r (f y)
  rw [map_add]

theorem represents_transport (f : V ≃ₗ[ℚ] W) (U : even q ≃ₗ[ℚ] even (r.comp f.toLinearMap))
    {A : Module.End ℚ V} (hU : Quadratic.ExactImage U A) :
    Represents (transport f U) f A := by
  intro e he b
  have hi := hU e he (fun x y => b x (f y))
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨z, rfl⟩ := f.surjective d
    obtain ⟨a, c, hc⟩ := hi.mp ⟨z, hd, fun x y => by
      rw [← trace_transport f U, h]⟩
    refine ⟨a, c, fun x y => ?_⟩
    obtain ⟨w, rfl⟩ := f.surjective y
    exact (hc x w).trans (pull_polar _ _ _ _)
  · rintro ⟨a, c, hc⟩
    obtain ⟨d, hd, h⟩ := hi.mpr ⟨a, c, fun x y => by rw [hc, pull_polar]⟩
    refine ⟨f d, hd, fun x y => ?_⟩
    obtain ⟨w, rfl⟩ := f.surjective y
    rw [trace_transport]
    exact h x w
end Descent

end KS

end TruthMines.KugaSatakeContractions
