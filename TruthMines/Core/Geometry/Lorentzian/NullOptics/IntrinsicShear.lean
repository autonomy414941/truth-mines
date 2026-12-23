module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.AlignedFrame
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Shear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Intrinsic screen estimate for irrotational affine null congruences -/
@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : M}
local notation "V" => TangentSpace I p

/-- No null tetrad is assumed: the signed orthonormal frame is constructed
from the nonzero null vector and any timelike observer, separately at each point.
A self-adjoint endomorphism of the screen has nonnegative squared shear. -/
theorem expansion_sq_le_trace_square (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4) {k : V} (hk : k ≠ 0) (hkk : g.form p k k = 0)
    (B : V →ₗ[ℝ] V) (hgeo : B k = 0) (hnull : ∀ v, g.form p k (B v) = 0)
    (twist : ∀ u v, g.form p k u = 0 → g.form p k v = 0 →
      g.form p u (B v) = g.form p v (B u)) :
    (LinearMap.trace ℝ V B)^2 ≤ 2 * LinearMap.trace ℝ V (B * B) := by
  classical
  obtain ⟨t, htt, _⟩ := g.index_one p
  let a := -(g.form p t k)
  have ha : a ≠ 0 := by
    intro h
    have htk : g.form p t k = 0 := neg_eq_zero.mp h
    have z := (screen_nonneg_eq_zero g hk hkk ((g.symmetric p k t).trans htk)).1
    linarith
  have htk : g.form p t k = -a := by simp [a]
  have hkt : g.form p k t = -a := (g.symmetric p k t).trans htk
  let u := a⁻¹ • k - t
  have htu : g.form p t u = 0 := by
    simp [u, htk, htt, smul_eq_mul, ha]
  have huu : g.form p u u = 1 := by
    simp [u, smul_eq_mul, hkk, htt, hkt, htk, ha]
  obtain ⟨b, hb0, hb1, gram⟩ := ObserverFrame.observer_basis_signed_pair g hdim htt htu huu
  have axis : b 0 + b 1 = a⁻¹ • k := by rw [hb0, hb1]; dsimp [u]; abel
  have geo : B (b 0 + b 1) = 0 := by simp [axis, hgeo]
  have null : ∀ v, g.form p (b 0 + b 1) (B v) = 0 := by
    intro v; simp [axis, hnull]
  have ker (j : Fin 4) (h0 : j ≠ 0) (h1 : j ≠ 1) : g.form p k (b j) = 0 := by
    have z : g.form p (b 0 + b 1) (b j) = 0 := by
      simp [gram, Ne.symm h0, Ne.symm h1]
    rw [axis] at z
    simpa [smul_eq_mul, ha] using z
  have sh := trace_square_shear_signed g b B gram geo null
    (twist (b 2) (b 3) (ker 2 (by decide) (by decide)) (ker 3 (by decide) (by decide)))
  nlinarith [sq_nonneg (g.form p (b 2) (B (b 2)) - g.form p (b 3) (B (b 3))),
    sq_nonneg (2 * g.form p (b 2) (B (b 3)))]

end TruthMines.Core.Geometry.Lorentzian.NullOptics
