module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Residue
public import Mathlib.Algebra.Quaternion

/-!
# The ramified quaternion factor

Over the local field at each selected prime the quaternion algebra that
occurs in the even Clifford algebra is a division algebra. The inverse
is obtained by conjugation and division by the anisotropic reduced norm.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MixedRamification

namespace Local

open scoped Quaternion

variable {p : ℕ} [Fact p.Prime] {b : ℚ_[p]}

/-- The reduced norm in coordinates in the local quaternion algebra. -/
def nrd (x : ℍ[ℚ_[p], (2 : ℚ_[p]), b]) :=
  x.re ^ 2 - 2 * x.imI ^ 2 - b * (x.imJ ^ 2 - 2 * x.imK ^ 2)

theorem nrd_ne_zero (hp : ¬IsSquare (2 : ZMod p)) (hb : ‖b‖ = (p : ℝ)⁻¹)
    (x : ℍ[ℚ_[p], (2 : ℚ_[p]), b]) (hx : x ≠ 0) : nrd x ≠ 0 := by
  intro h
  obtain ⟨hr, hi, hj, hk⟩ := anisotropic hp hb x.re x.imI x.imJ x.imK (sub_eq_zero.mp h)
  exact hx (QuaternionAlgebra.ext hr hi hj hk)

theorem mul_conj (x : ℍ[ℚ_[p], (2 : ℚ_[p]), b]) :
    x * star x = algebraMap ℚ_[p] ℍ[ℚ_[p], (2 : ℚ_[p]), b] (nrd x) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  apply QuaternionAlgebra.ext <;> simp [nrd] <;> ring

theorem conj_mul (x : ℍ[ℚ_[p], (2 : ℚ_[p]), b]) :
    star x * x = algebraMap ℚ_[p] ℍ[ℚ_[p], (2 : ℚ_[p]), b] (nrd x) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  apply QuaternionAlgebra.ext <;> simp [nrd] <;> ring

theorem quaternion_division (hp : ¬IsSquare (2 : ZMod p)) (hb : ‖b‖ = (p : ℝ)⁻¹)
    (x : ℍ[ℚ_[p], (2 : ℚ_[p]), b]) (hx : x ≠ 0) : IsUnit x := by
  have hn := nrd_ne_zero hp hb x hx
  refine ⟨⟨x, (nrd x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, mul_conj, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  · rw [smul_mul_assoc, conj_mul, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]

end Local

end TruthMines.MixedRamification
