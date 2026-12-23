module

public import TruthMines.OddTrace.Residue
public import Mathlib.Algebra.Quaternion

/-!
# The ramified quaternion factor

Over the local field at each selected prime the quaternion algebra that
occurs in the even Clifford algebra is a division algebra. The inverse
is obtained by conjugation and division by the anisotropic reduced norm.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddTrace

namespace Local

open scoped Quaternion

variable {p : ℕ} [Fact p.Prime] {b : ℚ_[p]}

/-- The reduced norm in coordinates in the local quaternion algebra. -/
def nrd (x : ℍ[ℚ_[p], (5 : ℚ_[p]), b]) :=
  x.re ^ 2 - 5 * x.imI ^ 2 - b * (x.imJ ^ 2 - 5 * x.imK ^ 2)

def Anisotropic (b : ℚ_[p]) : Prop :=
  ∀ x : ℍ[ℚ_[p], (5 : ℚ_[p]), b], x ≠ 0 → nrd x ≠ 0

theorem inert (hp : ¬IsSquare (5 : ZMod p)) (hb : ‖b‖ = (p : ℝ)⁻¹) : Anisotropic b := by
  intro x hx h
  have he : ¬IsSquare ((5 : ℕ) : ZMod p) := by simpa using hp
  have hm : x.re^2 - ((5 : ℕ) : ℚ_[p]) * x.imI^2 =
      b * (x.imJ^2 - ((5 : ℕ) : ℚ_[p]) * x.imK^2) := by
    unfold nrd at h
    simpa using (sub_eq_zero.mp h)
  obtain ⟨hr, hi, hj, hk⟩ := anisotropic he hb _ _ _ _ hm
  exact hx (QuaternionAlgebra.ext hr hi hj hk)

scoped instance five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem at_five {a : ℕ} (h : ¬IsSquare (a : ZMod 5)) : Anisotropic (a : ℚ_[5]) := by
  intro x hx hz
  have hv : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 5))
  have he : x.re^2 - (a : ℚ_[5]) * x.imJ^2 =
      5 * (x.imI^2 - (a : ℚ_[5]) * x.imK^2) := by
    unfold nrd at hz
    linear_combination hz
  obtain ⟨hr,hj,hi,hk⟩ := anisotropic h hv _ _ _ _ he
  exact hx (QuaternionAlgebra.ext hr hi hj hk)

theorem mul_conj (x : ℍ[ℚ_[p], (5 : ℚ_[p]), b]) :
    x * star x = algebraMap ℚ_[p] ℍ[ℚ_[p], (5 : ℚ_[p]), b] (nrd x) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  apply QuaternionAlgebra.ext <;> simp [nrd] <;> ring

theorem conj_mul (x : ℍ[ℚ_[p], (5 : ℚ_[p]), b]) :
    star x * x = algebraMap ℚ_[p] ℍ[ℚ_[p], (5 : ℚ_[p]), b] (nrd x) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  apply QuaternionAlgebra.ext <;> simp [nrd] <;> ring

theorem quaternion_division (h : Anisotropic b)
    (x : ℍ[ℚ_[p], (5 : ℚ_[p]), b]) (hx : x ≠ 0) : IsUnit x := by
  have hn := h x hx
  refine ⟨⟨x, (nrd x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, mul_conj, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  · rw [smul_mul_assoc, conj_mul, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]

end Local

end TruthMines.OddTrace
