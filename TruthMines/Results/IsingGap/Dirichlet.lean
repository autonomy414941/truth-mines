module

public import TruthMines.Results.IsingGap.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dirichlet comparisons and irreducibility. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V}

theorem generator_pair (hJ : Ferromagnetic J) (f g : Obs V) :
    pairing J f (generator J g) = ∑ i, pairing J (residual J i f) (residual J i g) := by
  rw [generator, pair_sum]
  exact sum_congr rfl fun i _ => residual_pair hJ i f g

theorem self_adjoint (hJ : Ferromagnetic J) (f g : Obs V) :
    pairing J f (generator J g) = pairing J g (generator J f) := by
  rw [generator_pair hJ, generator_pair hJ]
  exact sum_congr rfl fun i _ => pairing_comm _ _ _

theorem dirichlet_nonneg (hJ : Ferromagnetic J) (f : Obs V) :
    0 ≤ pairing J f (generator J f) := by
  rw [generator_pair hJ]
  exact sum_nonneg fun _ _ => pairing_nonneg _ _

theorem generator_centered (hJ : Ferromagnetic J) (f : Obs V) : Centered J (generator J f) := by
  rw [Centered, pairing_comm, generator, pair_sum]
  exact sum_eq_zero fun i _ => residual_orthogonal hJ _ _ _ (by simp)

theorem dirichlet_pos (hJ : Ferromagnetic J) {f : Obs V} (hf : Centered J f) (hne : f ≠ 0) :
    0 < pairing J f (generator J f) := by
  by_contra! h
  have he := (dirichlet_nonneg hJ f).antisymm h
  rw [generator_pair hJ] at he
  have hr (i : V) : residual J i f = 0 := paired_zero
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => pairing_nonneg _ _)).mp he.symm i (mem_univ i))
  have hd (i : V) : diff i f = 0 := by
    ext x
    have hh := congrFun (hr i) x
    rw [residual_apply, Pi.zero_apply] at hh
    have hc : spin i x ≠ bias J i x := by
      intro hx
      have := bias_abs J i x
      rw [← hx, spin_abs] at this
      exact lt_irrefl _ this
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc)
  have hc : f = coeff f ∅ • (1 : Obs V) := by
    ext x
    simpa using diff_zero_constant hd x
  have ht := pairing_pos J (one_ne_zero : (1 : Obs V) ≠ 0)
  rw [Centered, hc, scale_pair] at hf
  have hh := (mul_eq_zero.mp hf).resolve_right ht.ne'
  exact hne (by rw [hc, hh, zero_smul])

theorem increasing_pair (hJ : Ferromagnetic J) {f g : Obs V} (hf : Increasing f)
    (hg : Increasing g) : 0 ≤ pairing J f (generator J g) := by
  rw [generator_pair hJ]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro x _
  rw [residual_apply, residual_apply]
  have h := mul_nonneg (gibbs_pos J x).le
    (mul_nonneg (sq_nonneg (spin i x - bias J i x)) (mul_nonneg (hf i x) (hg i x)))
  linarith

theorem projection_minimal (hJ : Ferromagnetic J) (i : V) (f g : Obs V)
    (hg : ∀ x, g (flipAt i x) = g x) :
    pairing J (residual J i f) (residual J i f) ≤ pairing J (f - g) (f - g) := by
  let d := update J i f - g
  have hd := residual_orthogonal hJ i f d (by simp [d, update_flip hJ, hg])
  rw [show f - g = residual J i f + d by unfold residual d; abel,
    add_pair, pair_add, pair_add, pairing_comm _ _ d, hd]
  linarith [pairing_nonneg J d]

end TruthMines.Results.IsingGap
