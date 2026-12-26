module

public import TruthMines.Results.BicyclicCoinvariants.Weierstrass
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.NoncommRing

/-!
# Matrix reduction and the binomial relation for one layer
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

open Matrix PowerSeries

def residue : Mat p s →+* Matrix (Fin s) (Fin s) (ZMod p) :=
  (PadicInt.toZMod.comp PowerSeries.constantCoeff).mapMatrix

@[simp] theorem residue_p : residue (p : Mat p s) = 0 := by
  rw [map_natCast]
  by_cases h : Nonempty (Fin s)
  · exact CharP.cast_eq_zero _ p
  · let : IsEmpty (Fin s) := not_nonempty_iff.mp h
    exact Subsingleton.elim _ _

@[simp] theorem cast_p_matrix (p s : ℕ) [Fact p.Prime] :
    (p : Matrix (Fin s) (Fin s) (ZMod p)) = 0 := by
  rw [← map_natCast (residue (p := p) (s := s)), residue_p]

@[simp] theorem residue_Y : residue (Y p s) = 0 := by
  ext i j
  simp [residue, Y, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]

theorem unit_lift {A : Mat p s} (h : IsUnit (residue A)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
    ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  rw [Matrix.isUnit_iff_isUnit_det, residue, ← RingHom.map_det, RingHom.comp_apply] at h
  exact h.ne_zero

theorem unit_one {A : Mat p s} (h : residue A = 1) : IsUnit A :=
  unit_lift (by rw [h]; exact isUnit_one)

theorem unit_frob {H : Mat p s} (h : IsUnit (H^p-H)) : IsUnit ((H^p)^p - H^p) := by
  apply unit_lift
  by_cases hn : Nonempty (Fin s)
  · have he := (h.map residue).pow p
    rw [map_sub, map_pow, sub_pow_char_of_commute p ((Commute.refl _).pow_left p)] at he
    simpa only [map_sub, map_pow] using he
  · let : IsEmpty (Fin s) := not_nonempty_iff.mp hn
    rw [Subsingleton.elim (residue _) 1]
    exact isUnit_one

def step (Z : Mat p s) : Mat p s := (1+Z)^p - 1

@[simp] theorem omega_zero (Z : Mat p s) : omegaAt 0 Z = Z := by simp [omegaAt]

theorem omega_succ (j : ℕ) (Z : Mat p s) :
    omegaAt (j+1) Z = step (omegaAt j Z) := by
  simp [omegaAt, step, pow_succ, pow_mul]

theorem residue_omega {Z : Mat p s} (h : residue Z = 0) (j : ℕ) :
    residue (omegaAt j Z) = 0 := by simp [omegaAt, h]

theorem central_Y (j : ℕ) (Z : Mat p s) : Commute (omegaAt j (Y p s)) Z :=
  (((Commute.one_left Z).add_left (show Commute (Y p s) Z from
    Algebra.commutes _ _)).pow_left _).sub_left (Commute.one_left Z)

theorem step_formula (Z : Mat p s) (h : residue Z = 0) :
    ∃ V : Mat p s, residue V = 1 ∧ step Z = Z^p + (p : Mat p s) * (Z * V) := by
  have hp := (Fact.out : p.Prime)
  let S := ((range p).erase 0).erase 1
  let W (k : ℕ) := Z^(k-1) * ((p.choose k / p : ℕ) : Mat p s)
  have ht (k : ℕ) (hk : k ∈ S) : 1 < k ∧ k < p := by
    simp [S] at hk
    omega
  have e (k : ℕ) (hk : k ∈ S) :
      Z^k * (p.choose k : Mat p s) = (p : Mat p s) * (Z * W k) := by
    obtain ⟨hk', hk''⟩ := ht k hk
    have hd := hp.dvd_choose_self (show k ≠ 0 by omega) hk''
    unfold W
    rw [← mul_assoc Z, ← pow_succ', Nat.sub_add_cancel (by omega), ← mul_assoc,
      Nat.cast_comm p (Z^k), mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have h0 : 0 ∈ range p := mem_range.mpr hp.pos
  have h1 : 1 ∈ (range p).erase 0 := mem_erase.mpr ⟨one_ne_zero, mem_range.mpr hp.one_lt⟩
  refine ⟨1 + ∑ k ∈ S, W k, ?_, ?_⟩
  · rw [map_add, map_one, map_sum, sum_eq_zero, add_zero]
    intro k hk
    have hk' := (ht k hk).1
    simp [W, h, zero_pow (show k-1 ≠ 0 by omega)]
  · rw [step, add_comm 1, (Commute.one_right Z).add_pow, sum_range_succ,
      ← sum_erase_add _ _ h0, ← sum_erase_add _ _ h1]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right,
      pow_one, Nat.choose_one_right]
    rw [sum_congr (s₁ := S) rfl e, ← mul_sum, ← mul_sum, ← Nat.cast_comm p Z]
    noncomm_ring

end TruthMines.Results.BicyclicCoinvariants
