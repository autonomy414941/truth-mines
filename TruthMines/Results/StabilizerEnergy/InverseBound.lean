module

public import TruthMines.Results.StabilizerEnergy.ReadoutEntropy

/-!
# An inverse-diagonal estimate from operator domination
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

namespace Density

variable {n : ℕ} (ω : Density n)

/-- The values of the diagonal of the reference density. -/
def d (x : Bits n) : ℝ := energy ω.op (standard x)

theorem d_nonneg (x : Bits n) : 0 ≤ ω.d x := ω.nonneg _

theorem diag_energy (h : ω.diagonal) (u : Vec n) :
    energy ω.op u = ∑ x, ω.d x * ‖u x‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Bits n) ℂ
  rw [energy, ← b.sum_inner_mul_inner, Complex.re_sum]
  apply sum_congr rfl
  intro x _
  change (⟪u, standard x⟫_ℂ * ⟪standard x, ω.op u⟫_ℂ).re = _
  rw [← ω.symm, h, inner_smul_left, Complex.conj_ofReal, mul_left_comm, norm_pair,
    ← Complex.ofReal_mul, Complex.ofReal_re, norm_inner_symm, std_inner]
  rfl

def invVec (v : Vec n) : Vec n :=
  WithLp.toLp 2 fun x => (((ω.d x)⁻¹ : ℝ) : ℂ) * v x

def inverseWeight (v : Vec n) : ℝ := ∑ x, (ω.d x)⁻¹ * ‖v x‖ ^ 2

theorem inverseWeight_nonneg (v : Vec n) : 0 ≤ ω.inverseWeight v :=
  sum_nonneg fun x _ => mul_nonneg (inv_nonneg.mpr (ω.d_nonneg x)) (sq_nonneg _)

theorem inv_inner (v : Vec n) : ⟪v, ω.invVec v⟫_ℂ = (ω.inverseWeight v : ℂ) := by
  let b := EuclideanSpace.basisFun (Bits n) ℂ
  rw [← b.sum_inner_mul_inner, inverseWeight, Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  change ⟪v, standard x⟫_ℂ * ⟪standard x, ω.invVec v⟫_ℂ = _
  rw [std_inner]
  change ⟪v, standard x⟫_ℂ * (((ω.d x)⁻¹ : ℝ) * (v x : ℂ)) = _
  rw [mul_left_comm, ← std_inner x v, norm_pair, norm_inner_symm, Complex.ofReal_mul]

theorem inv_energy (h : ω.diagonal) (v : Vec n) :
    energy ω.op (ω.invVec v) = ω.inverseWeight v := by
  rw [diag_energy _ h, inverseWeight]
  apply sum_congr rfl
  intro x _
  change ω.d x * ‖(((ω.d x)⁻¹ : ℝ) : ℂ) * v x‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  by_cases hc : ω.d x = 0
  · simp [hc]
  rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

variable {ω} {ρ : Density n} {R : ℝ}

theorem one_component (ρ : Density n) (u : Vec n) (i : Eig n) :
    ρ.p i * ‖⟪u, ρ.b i⟫_ℂ‖ ^ 2 ≤ energy ρ.op u := by
  rw [ρ.energy_spec]
  exact single_le_sum (f := fun j => ρ.p j * ‖⟪u, ρ.b j⟫_ℂ‖ ^ 2)
    (fun _ _ => mul_nonneg (ρ.p_pos _) (sq_nonneg _)) (mem_univ i)

theorem below.inverse (h : ρ.below ω R) (hr : 0 < R) (hd : ω.diagonal) (i : Eig n) :
    ρ.p i * ω.inverseWeight (ρ.b i) ≤ R := by
  let v := ρ.b i
  have hi := (ρ.one_component (ω.invVec v) i).trans (h _)
  change ρ.p i * ‖⟪ω.invVec v, v⟫_ℂ‖ ^ 2 ≤ R * energy ω.op (ω.invVec v) at hi
  rw [norm_inner_symm, inv_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs, ω.inv_energy hd,
    pow_two, ← mul_assoc] at hi
  rcases (ω.inverseWeight_nonneg v).eq_or_lt with hz | hp
  · change ρ.p i * ω.inverseWeight v ≤ _
    rw [← hz, mul_zero]
    exact hr.le
  exact le_of_mul_le_mul_right hi hp

theorem below.support (h : ρ.below ω R) (hr : 0 < R) (x : Bits n) (hx : 0 < ρ.d x) :
    0 < ω.d x := by
  exact pos_of_mul_pos_right (lt_of_lt_of_le hx (h (standard x))) hr.le

theorem below.row_support (h : ρ.below ω R) (hr : 0 < R)
    (i : Eig n) (hp : 0 < ρ.p i) (x : Bits n) (hx : 0 < ‖ρ.b i x‖ ^ 2) :
    0 < ω.d x := by
  apply h.support hr
  have hi := ρ.one_component (standard x) i
  rw [std_inner] at hi
  exact (mul_pos hp hx).trans_le hi

end Density

end TruthMines.Results.StabilizerEnergy
