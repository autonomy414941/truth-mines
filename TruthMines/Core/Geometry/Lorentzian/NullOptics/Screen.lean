module

public import TruthMines.Core.Geometry.Lorentzian.CausalCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positivity on the null screen
The restriction of a Lorentzian form to the orthogonal complement of a
nonzero null direction is semidefinite, with radical exactly that direction.
This is the algebraic input for the shear norm on the optical screen.
-/
@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : M}
local notation "V" => TangentSpace I p

/-- The nonnegative form on a null hyperplane has precisely its generator
as null space. The proof does not put a positive metric on spacetime. -/
theorem screen_nonneg_eq_zero (g : LorentzianMetric I M)
    {k v : V} (hk : k ≠ 0) (hkk : g.form p k k = 0) (hkv : g.form p k v = 0) :
    0 ≤ g.form p v v ∧ (g.form p v v = 0 ↔ ∃ c : ℝ, v = c • k) := by
  obtain ⟨t, _, ht⟩ := g.index_one p
  have htk : g.form p t k ≠ 0 := by
    intro hz
    exact (ht k hz hk).ne' hkk
  let c := g.form p t v / g.form p t k
  let w := v - c • k
  have hc : c * g.form p t k = g.form p t v := div_mul_cancel₀ _ htk
  have htw : g.form p t w = 0 := by simp [w, smul_eq_mul, hc]
  have hvk : g.form p v k = 0 := by rw [g.symmetric p v k, hkv]
  have hww : g.form p w w = g.form p v v := by
    simp [w, smul_eq_mul, hkv, hvk, hkk]
  constructor
  · by_cases hw : w = 0
    · rw [← hww, hw]; simp
    · exact hww ▸ (ht w htw hw).le
  · constructor
    · intro hv
      have hw : w = 0 := by
        by_contra hn
        have hp := ht w htw hn
        rw [hww, hv] at hp
        exact lt_irrefl 0 hp
      exact ⟨c, sub_eq_zero.mp hw⟩
    · rintro ⟨a, rfl⟩
      simp [smul_eq_mul, hkk]

end TruthMines.Core.Geometry.Lorentzian.NullOptics
