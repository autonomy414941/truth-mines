module

public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Intrinsic Einstein equation with cosmological constant on a smooth Lorentzian manifold

Generalizes `LorentzianMetric.IsVacuum` (`Ric(g) = 0`) to arbitrary cosmological
constant `Λ : ℝ` (`Ric(g) = Λ g`), using the actual smooth metric-compatible,
torsion-free Levi-Civita connection on the manifold without coordinate artifacts.
-/

@[expose] public section
set_option autoImplicit false
open Set Bundle
open scoped Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
open CurvatureOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth Lorentzian metric satisfies the Einstein field equation with
cosmological constant `Λ` (`Ric(g) = Λ g`) if its smooth metric-compatible,
torsion-free Levi-Civita connection has bilinear Ricci tensor equal to
`Λ • g.form` in every fibre. -/
def IsEinstein (g : LorentzianMetric I M) (Λ : ℝ) : Prop :=
  ∃ D : CovariantDerivative I E (TangentSpace I : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D ∧ ∃ ht : D.torsion = 0,
      ∃ hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U,
        ∀ p : M, ricciTensor D hs ht p = Λ • g.toPseudoRiemannianMetric.form p

/-- Zero cosmological constant (`Λ = 0`) recovers `IsVacuum` identically. -/
theorem isVacuum_iff_isEinstein_zero (g : LorentzianMetric I M) :
    g.IsVacuum ↔ g.IsEinstein 0 := by
  have hz (p : M) : (0 : ℝ) • g.toPseudoRiemannianMetric.form p = 0 := by
    ext u v; simp
  constructor <;> rintro ⟨D, hD, ht, hs, hp⟩ <;>
    refine ⟨D, hD, ht, hs, fun p => ?_⟩
  · rw [hz]; exact hp p
  · rw [← hz p]; exact hp p

end TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
