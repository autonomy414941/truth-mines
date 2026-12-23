module

public import TruthMines.BiquadraticDicksonK3.TensorQuartic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Complete splitting and the four tensor roots

A square nonzero discriminant gives an inverse pair of distinct
roots for each trace. Products from different pairs cannot coincide
unless the squared traces agree.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Polynomial

variable {K : Type*} [Field K]

theorem overlap {r u : K} (hr : r ≠ 0) (hu : u ≠ 0) (h : r*u = r⁻¹*u⁻¹) :
    (r+r⁻¹)^2 = (u+u⁻¹)^2 := by
  have e : r^2 * u^2 = 1 := by
    calc
      _ = r*u*(r*u) := by ring
      _ = 1 := by rw [show r*u*(r*u) = r*u*(r⁻¹*u⁻¹) from congrArg (r*u*·) h]; field_simp
  field_simp
  linear_combination (r^2-u^2)*e

theorem four_distinct {r u : K} (hr : r ≠ 0) (hu : u ≠ 0)
    (hr' : r ≠ r⁻¹) (hu' : u ≠ u⁻¹) (ht : (r+r⁻¹)^2 ≠ (u+u⁻¹)^2) :
    Function.Injective ![r*u,r*u⁻¹,r⁻¹*u,r⁻¹*u⁻¹] := by
  have ha : r*u ≠ r*u⁻¹ := fun h => hu' (mul_left_cancel₀ hr h)
  have hb : r*u ≠ r⁻¹*u := fun h => hr' (mul_right_cancel₀ hu h)
  have hc : r*u ≠ r⁻¹*u⁻¹ := fun h => ht (overlap hr hu h)
  have hd : r*u⁻¹ ≠ r⁻¹*u := by
    intro h
    apply ht
    simpa only [inv_inv, add_comm u⁻¹] using
      overlap hr (inv_ne_zero hu) (by rw [inv_inv]; exact h)
  have he : r*u⁻¹ ≠ r⁻¹*u⁻¹ := fun h => hr' (mul_right_cancel₀ (inv_ne_zero hu) h)
  have hf : r⁻¹*u ≠ r⁻¹*u⁻¹ := fun h => hu' (mul_left_cancel₀ (inv_ne_zero hr) h)
  intro i j e
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hc, hd, he, hf, ha.symm, hb.symm, hc.symm, hd.symm, he.symm, hf.symm] at e ⊢

variable [CharZero K]

theorem trace_root {s : K} (hs : IsSquare (s^2-4)) (hn : s^2-4 ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ r ≠ r⁻¹ ∧ r+r⁻¹ = s := by
  obtain ⟨a,ha⟩ := hs
  have he : ((s-a)/2)*((s+a)/2) = 1 := by
    linear_combination ha / 4
  have hp := eq_inv_of_mul_eq_one_left he
  refine ⟨(s+a)/2, right_ne_zero_of_mul (he.trans_ne one_ne_zero), ?_, ?_⟩
  · rw [← hp]
    intro e
    have h : a = 0 := by linear_combination e
    exact hn (by rw [ha, h, zero_mul])
  · rw [← hp]
    ring

theorem tensor_split {s t : K} (hs : IsSquare (s^2-4)) (ht : IsSquare (t^2-4))
    (hn : s^2-4 ≠ 0) (hm : t^2-4 ≠ 0) (h : s^2 ≠ t^2) :
    (tensorPoly s t).Splits ∧ (tensorPoly s t).Separable := by
  obtain ⟨r,hr,hr',rfl⟩ := trace_root hs hn
  obtain ⟨u,hu,hu',rfl⟩ := trace_root ht hm
  constructor
  · rw [tensor_roots hr hu]
    exact (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul
      (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  · let f : Fin 4 → K := ![r*u,r*u⁻¹,r⁻¹*u,r⁻¹*u⁻¹]
    have he : tensorPoly (r+r⁻¹) (u+u⁻¹) = ∏ i, (X - C (f i)) := by
      rw [tensor_roots hr hu, Fin.prod_univ_four]
      rfl
    rw [he, separable_prod_X_sub_C_iff]
    exact four_distinct hr hu hr' hu' h

end Sample


end TruthMines.BiquadraticDicksonK3
