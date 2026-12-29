module

public import TruthMines.Results.StabilizerEnergy.ReadoutEntropy

/-!
# Testing operator order on densities and commuting contractions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n : ℕ}

def ket (x : Vec n) : Op n where
  toFun y := ⟪x, y⟫_ℂ • x
  map_add' v w := by rw [inner_add_right, add_smul]
  map_smul' c v := by rw [inner_smul_right, mul_smul]; rfl

theorem ket_apply (x y : Vec n) : ket x y = ⟪x, y⟫_ℂ • x := rfl

theorem ket_symm (x : Vec n) : (ket x).IsSymmetric := by
  intro v w
  rw [ket_apply, ket_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem ket_energy (x y : Vec n) : energy (ket x) y = ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [energy, ket_apply, inner_smul_right, norm_pair, Complex.ofReal_re]

theorem ket_mass (x : Vec n) : rtr (ket x) = ‖x‖ ^ 2 := by
  rw [rtr_eq _ (EuclideanSpace.basisFun (Bits n) ℂ)]
  simp_rw [ket_energy]
  exact basis_left _ _

namespace Density

variable (ρ σ : Density n)

def vectorState (x : Vec n) (hx : ‖x‖ = 1) : Density n where
  op := ket x
  symm := ket_symm x
  nonneg y := by rw [ket_energy]; exact sq_nonneg _
  mass := (ket_mass x).trans (by rw [hx, one_pow])

theorem avg_vector (x : Vec n) (hx : ‖x‖ = 1) :
    ρ.avg (vectorState x hx).op = energy ρ.op x := by
  rw [ρ.avg_spec, ρ.energy_spec]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (ket_energy _ _)

theorem flip_avg : ρ.avg σ.op = σ.avg ρ.op := rtr_comm _ _

theorem root_energy (u : Vec n) :
    ‖ρ.through Real.sqrt u‖ ^ 2 = energy ρ.op u := by
  rw [← basis_right ρ.b, ρ.energy_spec]
  apply sum_congr rfl
  intro i _
  have e : ⟪ρ.b i, ρ.through Real.sqrt u⟫_ℂ =
      (Real.sqrt (ρ.p i) : ℂ) * ⟪ρ.b i, u⟫_ℂ := by
    rw [through_apply, inner_sum]
    simp [inner_smul_right, orthonormal_iff_ite.mp ρ.b.orthonormal]
  rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ρ.p_pos _),
    norm_inner_symm]

theorem invariant_test {T : Op n} (h : Commute ρ.op T) (hc : ∀ x, ‖T x‖ ≤ ‖x‖)
    (u : Vec n) : energy ρ.op (T u) ≤ energy ρ.op u := by
  have e : ρ.through Real.sqrt (T u) = T (ρ.through Real.sqrt u) :=
    LinearMap.congr_fun (ρ.through_comm h Real.sqrt).eq u
  rw [← ρ.root_energy, ← ρ.root_energy, e]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc _) 2

variable {ρ} {ω : Density n} {R : ℝ}

theorem below.all_tests (h : ρ.below ω R) (σ : Density n) :
    ρ.avg σ.op ≤ R * ω.avg σ.op := by
  rw [flip_avg ρ, flip_avg ω, σ.avg_spec, σ.avg_spec, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (h _) (σ.p_pos i)

theorem below_of_tests (h : ∀ σ : Density n, ρ.avg σ.op ≤ R * ω.avg σ.op) :
    ρ.below ω R := by
  intro x
  by_cases hx : x = 0
  · simp [hx, energy]
  have e := h (vectorState _ (norm_normalized hx))
  rw [avg_vector, avg_vector] at e
  have he := mul_le_mul_of_nonneg_left e (sq_nonneg ‖x‖)
  rw [energy_normalized, mul_left_comm _ R, energy_normalized] at he
  exact he

end Density

end TruthMines.Results.StabilizerEnergy
