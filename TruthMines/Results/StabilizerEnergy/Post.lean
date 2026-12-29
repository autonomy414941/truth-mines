module

public import TruthMines.Results.StabilizerEnergy.Twirl
public import TruthMines.Results.StabilizerEnergy.Weak
import Mathlib.Tactic.Linarith

/-!
# Updating the reference budget after one successful weak test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m : ℕ} {S : Model n m} {A : Block n} {s R : ℝ}

namespace Density

theorem sandwich_symm {T U : Op n} (ht : T.IsSymmetric) (hu : U.IsSymmetric) :
    (T * U * T).IsSymmetric := by
  intro v w
  simp only [Module.End.mul_apply]
  rw [ht, hu, ht]

variable (ρ : Density n) {M : Op n}

theorem prob_trace (M : Op n) : rtr (M * ρ.op * M) = ρ.prob M := by
  rw [rtr_comm, ← mul_assoc]
  rfl

/-- Postselected density. The success probability is positive at every record. -/
def post (h : M.IsSymmetric) (hp : 0 < ρ.prob M) : Density n where
  op := (((ρ.prob M)⁻¹ : ℝ) : ℂ) • (M * ρ.op * M)
  symm := real_symm _ (sandwich_symm h ρ.symm)
  nonneg x := by
    rw [energy_real, sandwich_energy h]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (ρ.nonneg _)
  mass := by
    change rtr _ = _
    rw [rtr_real, prob_trace, inv_mul_cancel₀ hp.ne']

theorem post_energy (h : M.IsSymmetric) (hp : 0 < ρ.prob M) (x : Vec n) :
    ρ.prob M * energy (ρ.post h hp).op x = energy ρ.op (M x) := by
  change ρ.prob M * energy ((((ρ.prob M)⁻¹ : ℝ) : ℂ) • (M * ρ.op * M)) x = _
  rw [energy_real, sandwich_energy h, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem post_avg (h : M.IsSymmetric) (hp : 0 < ρ.prob M) (T : Op n) :
    (ρ.post h hp).avg T = ρ.avg (M * T * M) / ρ.prob M := by
  change rtr (T * ((((ρ.prob M)⁻¹ : ℝ) : ℂ) • (M * ρ.op * M))) = rtr (M*T*M*ρ.op) / _
  rw [mul_smul_comm, rtr_real, ← mul_assoc T, rtr_comm _ M, ← mul_assoc M, ← mul_assoc (M*T),
    div_eq_mul_inv, mul_comm]

theorem post_avg_le (h : M.IsSymmetric) (hp : 0 < ρ.prob M)
    (hc : ∀ v, ‖M v‖ ≤ ‖v‖) (σ : Density n) (he : Commute σ.op M) :
    (ρ.post h hp).avg σ.op ≤ ρ.avg σ.op / ρ.prob M := by
  rw [post_avg]
  apply div_le_div_of_nonneg_right _ hp.le
  apply ρ.avg_le
  intro x
  rw [sandwich_energy h]
  exact σ.invariant_test he hc x

theorem invariant.term {σ : Density n} {i : Fin m} (h : σ.invariant A) (hi : S.block i ≤ A) :
    Commute σ.op (S.term i) := by
  have e (p : Word n) (hp : p ∈ S.block i) (x : Vec n) :
      σ.op (pauli p x) = pauli p (σ.op x) := by
    have he : spin p (σ.op x) = σ.op (spin p x) :=
      LinearMap.congr_fun (h p (hi hp)).eq _
    rw [spin_apply, spin_apply, map_smul] at he
    exact smul_right_injective _ (phase_ne p) he.symm
  change _ * _ = _ * _
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, Model.term, LinearMap.sum_apply, map_sum]
  apply sum_congr rfl
  intro p hp
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, e p (mem_elements.mp hp)]

theorem invariant.weak_comm {σ : Density n} {i : Fin m} (h : σ.invariant A)
    (hi : S.block i ≤ A) (s : ℝ) : Commute σ.op (weak (S.term i) s) := by
  change _ * _ = _ * _
  rw [weak, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (h.term hi).eq]

theorem prob_pos (h : S.Effects) (i : Fin m) (hs : 0 < s) (hs' : s < 1) :
    0 < ρ.prob (weak (S.term i) s) :=
  (pow_pos (sub_pos.mpr hs') 2).trans_le (ρ.prob_lower h i hs hs'.le)

def pass (h : S.Effects) (i : Fin m) (hs : 0 < s) (hs' : s < 1) : Density n :=
  ρ.post (weak_symm _ _ (h.symmetric i)) (ρ.prob_pos h i hs hs')

variable {ρ} {ω : Density n}

theorem guarded.pass (hd : ρ.guarded ω A R) (h : S.Effects) (i : Fin m)
    (hs : 0 < s) (hs' : s < 1) :
    (ρ.pass h i hs hs').guarded ω (A ⊔ S.block i) (R / ρ.prob (weak (S.term i) s)) := by
  intro σ hσ
  have he := hd σ (fun p hp => hσ p (AddSubgroup.mem_sup_left hp))
  have he' := ρ.post_avg_le (weak_symm _ _ (h.symmetric i)) (ρ.prob_pos h i hs hs')
    (h.weak_contract i hs hs'.le) σ (hσ.weak_comm le_sup_right s)
  refine he'.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he (ρ.prob_pos h i hs hs').le

theorem prob_log (ρ : Density n) (h : S.Effects) (i : Fin m)
    (hs : 0 < s) (hs' : s ≤ 1/2) :
    -Real.log (ρ.prob (weak (S.term i) s)) ≤ 4*s := by
  have hs1 : s < 1 := by linarith
  have hs2 := sub_pos.mpr hs1
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs2)
  rw [Real.log_inv, ← one_div, le_sub_iff_add_le, le_div_iff₀ hs2] at hl
  have he := Real.log_le_log (pow_pos hs2 2) (ρ.prob_lower h i hs hs1.le)
  rw [Real.log_pow, Nat.cast_ofNat] at he
  have hb : -Real.log (1-s) ≤ 2*s := by
    apply le_of_mul_le_mul_right _ hs2
    nlinarith only [hl, mul_le_mul_of_nonneg_left hs' hs.le]
  linarith only [he, hb]

end Density

end TruthMines.Results.StabilizerEnergy
