module

public import TruthMines.Results.StabilizerEnergy.Density
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weak tests and their mass estimates for individual effects
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m : ℕ} (T : Op n) (s : ℝ)

def weak : Op n := 1 - (s : ℂ) • T

theorem weak_apply (x : Vec n) : weak T s x = x - (s : ℂ) • T x := rfl

theorem weak_symm (h : T.IsSymmetric) : (weak T s).IsSymmetric := by
  intro v w
  rw [weak_apply, weak_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, h]

theorem weak_norm (v : Vec n) :
    ‖weak T s v‖ ^ 2 = ‖v‖ ^ 2 - 2*s*energy T v + s^2 * ‖T v‖ ^ 2 := by
  rw [weak_apply, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_right]
  change ‖v‖^2 - 2 * ((s : ℂ) * ⟪v, T v⟫_ℂ).re + s^2 * ‖T v‖ ^ 2 = _
  rw [Complex.re_ofReal_mul, energy]
  ring

theorem inner_own (x : Vec n) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem sandwich_energy {T : Op n} (h : T.IsSymmetric) (U : Op n) (x : Vec n) :
    energy (T * U * T) x = energy U (T x) := by
  rw [energy, Module.End.mul_apply, Module.End.mul_apply, ← h]
  rfl

theorem sq_energy {T : Op n} (h : T.IsSymmetric) (x : Vec n) :
    energy (T*T) x = ‖T x‖^2 := by
  rw [energy, Module.End.mul_apply, ← h, inner_own]

theorem effect_sq (symm : T.IsSymmetric) (pos : ∀ v, 0 ≤ energy T v)
    (hc : ∀ v, ‖T v‖ ≤ ‖v‖) (x : Vec n) : ‖T x‖^2 ≤ energy T x := by
  have h := pos (x - T x)
  have hb := (le_abs_self _).trans (energy_bound hc (T x))
  rw [energy, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← symm x (T x), Complex.sub_re, Complex.sub_re, Complex.sub_re, inner_own] at h
  unfold energy at hb ⊢
  linarith only [h, hb]

namespace Model.Effects

variable {S : Model n m} {s} (h : S.Effects) (i : Fin m)

include h in
theorem weak_upper (v : Vec n) :
    ‖weak (S.term i) s v‖ ^ 2 ≤ ‖v‖ ^ 2 - (2*s-s^2) * energy (S.term i) v := by
  rw [weak_norm]
  have e := effect_sq _ (h.symmetric i) (h.nonneg i) (h.contract i) v
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg s)]

include h in
theorem weak_contract (hs : 0 < s) (hs' : s ≤ 1) (v : Vec n) :
    ‖weak (S.term i) s v‖ ≤ ‖v‖ := by
  have he : 0 ≤ 2*s - s^2 := by nlinarith only [hs, mul_le_mul_of_nonneg_left hs' hs.le]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (h.weak_upper i v).trans (sub_le_self _ (mul_nonneg he (h.nonneg i _)))

include h in
theorem weak_lower (hs : 0 < s) (hs' : s ≤ 1) (v : Vec n) (hv : ‖v‖ = 1) :
    (1-s)^2 ≤ ‖weak (S.term i) s v‖ ^ 2 := by
  apply pow_le_pow_left₀ (sub_nonneg.mpr hs')
  rw [weak_apply]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, hv]
  exact sub_le_sub_left (mul_le_of_le_one_right hs.le ((h.contract i _).trans_eq hv)) _

end Model.Effects

namespace Density
variable (ρ : Density n)

def prob (M : Op n) : ℝ := ρ.avg (M*M)

theorem prob_formula {M : Op n} (h : M.IsSymmetric) :
    ρ.prob M = ∑ i, ρ.p i * ‖M (ρ.b i)‖^2 := by
  rw [prob, avg_spec]
  simp_rw [sq_energy h]

theorem prob_lower {S : Model n m} (h : S.Effects) (i : Fin m)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    (1-s)^2 ≤ ρ.prob (weak (S.term i) s) := by
  rw [prob_formula _ (weak_symm _ _ (h.symmetric i))]
  calc
    _ = ∑ j, ρ.p j * (1-s)^2 := by rw [← sum_mul, ρ.p_sum, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (h.weak_lower i hs hs' _ (ρ.b.orthonormal.1 j)) (ρ.p_pos j)

theorem prob_upper {S : Model n m} (h : S.Effects) (i : Fin m) :
    ρ.prob (weak (S.term i) s) ≤ 1 - (2*s-s^2) * ρ.avg (S.term i) := by
  rw [ρ.prob_formula (weak_symm _ _ (h.symmetric i)), ρ.avg_spec]
  have he := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (h.weak_upper (s := s) i (ρ.b j)) (ρ.p_pos j)
  simp only [ρ.b.orthonormal.1, one_pow, mul_sub, mul_one, sum_sub_distrib, ρ.p_sum,
    mul_left_comm (ρ.p _) (2*s-s^2), ← mul_sum] at he
  exact he

end Density

end TruthMines.Results.StabilizerEnergy
