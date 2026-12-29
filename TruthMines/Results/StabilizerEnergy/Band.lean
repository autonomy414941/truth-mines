module

public import TruthMines.Results.StabilizerEnergy.Post
public import TruthMines.Results.StabilizerEnergy.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-step lower bound for surviving low energy weight
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m : ℕ} {S : Model n m} {a s : ℝ}

namespace Density

variable (ρ : Density n)

theorem real_switch (x y : Vec n) : (⟪y, ρ.op x⟫_ℂ).re = (⟪x, ρ.op y⟫_ℂ).re := by
  rw [← ρ.symm, ← inner_conj_symm, Complex.conj_re]

/-- The tangent inequality for the positive quadratic form of a density. -/
theorem tangent (x y : Vec n) (c : ℝ) :
    2*c * (⟪x, ρ.op y⟫_ℂ).re - c^2 * energy ρ.op x ≤ energy ρ.op y := by
  have h := ρ.nonneg (y - (c : ℂ) • x)
  simp only [energy, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_right,
    inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.sub_re] at h
  rw [ρ.real_switch x y] at h
  unfold energy
  linarith only [h]

theorem weak_sum (h : S.Effects) (s : ℝ) (k : Eig n) :
    (∑ i, (⟪h.basis k, ρ.op (weak (S.term i) s (h.basis k))⟫_ℂ).re) =
      (m - s * h.level k) * energy ρ.op (h.basis k) := by
  have he : ∑ i, S.term i (h.basis k) = (h.level k : ℂ) • h.basis k := by
    rw [← h.eigen, Model.hamiltonian, LinearMap.sum_apply]
  simp only [weak_apply, map_sub, map_smul, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.re_ofReal_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, ← inner_sum, ← map_sum, he]
  unfold energy
  ring

theorem survive_vector (h : S.Effects) (hs : 0 < s) (hc : 0 < 1-s*a)
    (k : Eig n) (hk : h.level k ≤ a*m) :
    m * (1-s*a)^2 * energy ρ.op (h.basis k) ≤
      ∑ i, energy ρ.op (weak (S.term i) s (h.basis k)) := by
  have hl := sum_le_sum (s := univ) fun i _ =>
    ρ.tangent (h.basis k) (weak (S.term i) s (h.basis k)) (1-s*a)
  rw [sum_sub_distrib, ← mul_sum, ρ.weak_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hl
  have hr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hs.le) hc.le)
    (ρ.nonneg (h.basis k))
  linarith only [hl, hr]

theorem band_le_one (h : S.Effects) (u : ℝ) : ρ.band h u ≤ 1 := by
  have hm : (∑ k, energy ρ.op (h.basis k)) = 1 := (rtr_eq ρ.op h.basis).symm.trans ρ.mass
  refine le_trans ?_ hm.le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ρ.nonneg _)

theorem survive (h : S.Effects) (hs : 0 < s) (hs' : s < 1) (hc : 0 < 1-s*a) :
    m * (1-s*a)^2 * ρ.band h (a*m) ≤
      ∑ i, ρ.prob (weak (S.term i) s) * (ρ.pass h i hs hs').band h (a*m) := by
  let I := univ.filter fun k => h.level k ≤ a*m
  change m * (1-s*a)^2 * (∑ k ∈ I, energy ρ.op (h.basis k)) ≤
    ∑ i, ρ.prob (weak (S.term i) s) * (∑ k ∈ I, energy (ρ.pass h i hs hs').op (h.basis k))
  simp only [mul_sum, pass, post_energy]
  rw [sum_comm]
  exact sum_le_sum fun k hk => ρ.survive_vector h hs hc k (mem_filter.mp hk).2

end Density

end TruthMines.Results.StabilizerEnergy
