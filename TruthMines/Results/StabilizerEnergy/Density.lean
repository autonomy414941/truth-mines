module

public import TruthMines.Results.StabilizerEnergy.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace expectations and spectral coordinates of a mixed state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n : ℕ} {ι : Type} [Fintype ι]

abbrev Eig (n : ℕ) := Fin (Module.finrank ℂ (Vec n))

def rtr (T : Op n) : ℝ := (LinearMap.trace ℂ (Vec n) T).re

theorem rtr_eq (T : Op n) (b : OrthonormalBasis ι ℂ (Vec n)) :
    rtr T = ∑ i, energy T (b i) := by
  rw [rtr, LinearMap.trace_eq_sum_inner T b, Complex.re_sum]
  rfl

theorem rtr_comm (T U : Op n) : rtr (T * U) = rtr (U * T) := by
  rw [rtr, rtr, LinearMap.trace_mul_comm]

theorem rtr_sum {α : Type} (s : Finset α) (T : α → Op n) :
    rtr (∑ i ∈ s, T i) = ∑ i ∈ s, rtr (T i) := by
  rw [rtr, map_sum, Complex.re_sum]
  rfl

theorem rtr_real (c : ℝ) (T : Op n) : rtr ((c : ℂ) • T) = c * rtr T := by
  simp [rtr]

theorem basis_right (b : OrthonormalBasis ι ℂ (Vec n)) (x : Vec n) :
    ∑ i, ‖⟪b i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (b.repr x)
  rw [LinearIsometryEquiv.norm_map] at h
  simpa only [OrthonormalBasis.repr_apply_apply] using h.symm

theorem basis_left (b : OrthonormalBasis ι ℂ (Vec n)) (x : Vec n) :
    ∑ i, ‖⟪x, b i⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [norm_inner_symm x]
  exact basis_right b x

theorem norm_pair (x y : Vec n) :
    ⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ = (‖⟪x, y⟫_ℂ‖ ^ 2 : ℝ) := by
  conv_lhs => rhs; rw [← inner_conj_symm]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem energy_eigen {T : Op n} {x : Vec n} {c : ℝ} (hx : ‖x‖ = 1) (he : T x = (c : ℂ) • x) :
    energy T x = c := by
  rw [energy, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp

namespace Density
variable (ρ : Density n)

def b : OrthonormalBasis (Eig n) ℂ (Vec n) := ρ.symm.eigenvectorBasis rfl

def p : Eig n → ℝ := ρ.symm.eigenvalues rfl

theorem spectral (i : Eig n) : ρ.op (ρ.b i) = (ρ.p i : ℂ) • ρ.b i :=
  ρ.symm.apply_eigenvectorBasis rfl i

theorem diag_b (i : Eig n) : energy ρ.op (ρ.b i) = ρ.p i :=
  energy_eigen (ρ.b.orthonormal.1 i) (ρ.spectral i)

theorem p_pos (i : Eig n) : 0 ≤ ρ.p i := by
  rw [← ρ.diag_b]
  exact ρ.nonneg _

theorem p_sum : ∑ i, ρ.p i = 1 := by
  rw [← ρ.mass]
  simp_rw [← ρ.diag_b]
  exact (rtr_eq ρ.op ρ.b).symm

def law : Law (Eig n) := ⟨ρ.p, ρ.p_pos, ρ.p_sum⟩

theorem norm_std (x : Bits n) : ‖standard x‖ = 1 :=
  (EuclideanSpace.basisFun (Bits n) ℂ).orthonormal.1 x

theorem dimmass : ∑ x, energy ρ.op (standard x) = 1 :=
  (rtr_eq ρ.op (EuclideanSpace.basisFun (Bits n) ℂ)).symm.trans ρ.mass

theorem avg_spec (T : Op n) : ρ.avg T = ∑ i, ρ.p i * energy T (ρ.b i) := by
  change rtr _ = _
  rw [rtr_eq _ ρ.b]
  apply sum_congr rfl
  intro i _
  rw [energy, Module.End.mul_apply, ρ.spectral, map_smul, inner_smul_right, energy]
  simp

theorem avg_sum {α : Type} (s : Finset α) (T : α → Op n) :
    ρ.avg (∑ i ∈ s, T i) = ∑ i ∈ s, ρ.avg (T i) := by
  simp only [avg, sum_mul, map_sum, Complex.re_sum]

theorem avg_le {T U : Op n} (h : ∀ x, energy T x ≤ energy U x) :
    ρ.avg T ≤ ρ.avg U := by
  rw [avg_spec, avg_spec]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (ρ.p_pos i)

theorem avg_nonneg {T : Op n} (h : ∀ x, 0 ≤ energy T x) : 0 ≤ ρ.avg T := by
  rw [avg_spec]
  exact sum_nonneg fun i _ => mul_nonneg (ρ.p_pos i) (h _)

theorem avg_upper {T : Op n} (h : ∀ x, ‖T x‖ ≤ ‖x‖) : ρ.avg T ≤ 1 := by
  rw [avg_spec, ← ρ.p_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (ρ.p_pos i)
  refine (le_abs_self _).trans ?_
  simpa [ρ.b.orthonormal.1 i] using energy_bound h (ρ.b i)

theorem energy_spec (x : Vec n) :
    energy ρ.op x = ∑ i, ρ.p i * ‖⟪x, ρ.b i⟫_ℂ‖ ^ 2 := by
  rw [energy, ← ρ.b.sum_inner_mul_inner, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← ρ.symm, ρ.spectral, inner_smul_left, Complex.conj_ofReal, mul_left_comm, norm_pair, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end Density

end TruthMines.Results.StabilizerEnergy
