/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Satake parameter from its inverse Euler polynomial

This moves the existing unramified induction uniqueness argument to a
dependency that the local spherical classification can reuse.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Polynomial

noncomputable section

namespace SatakeParameter

private theorem eulerProd_eval_zero (m : Multiset ℂˣ) :
    ((m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).eval 0 = 1 := by
  rw [eval_multiset_prod]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, ih]
    simp

private theorem eulerProd_ne_zero (m : Multiset ℂˣ) :
    (m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod ≠ 0 := by
  intro h0
  have h1 := eulerProd_eval_zero m
  rw [h0, eval_zero] at h1
  exact zero_ne_one h1

private theorem roots_one_sub_C_mul_X (α : ℂˣ) :
    (1 - C (α : ℂ) * X).roots = {((α : ℂ)⁻¹)} := by
  have hfac : (1 - C (α : ℂ) * X : Polynomial ℂ) = C (-(α : ℂ)) * (X - C ((α : ℂ)⁻¹)) := by
    apply Polynomial.funext
    intro z
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have hα : (α : ℂ) ≠ 0 := α.ne_zero
    field_simp [hα]
    ring
  rw [hfac, roots_C_mul _ (neg_ne_zero.mpr α.ne_zero), roots_X_sub_C]

private theorem roots_eulerProd (m : Multiset ℂˣ) :
    ((m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).roots =
      m.map fun α : ℂˣ => ((α : ℂ)⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons]
    have hne1 : (1 - C (a : ℂ) * X : Polynomial ℂ) ≠ 0 := by
      intro h0
      have h1 : (1 - C (a : ℂ) * X : Polynomial ℂ).eval 0 = 1 := by simp
      rw [h0, eval_zero] at h1
      exact zero_ne_one h1
    have hprod_ne : ((1 - C (a : ℂ) * X) * (s.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) ≠ 0 :=
      mul_ne_zero hne1 (eulerProd_ne_zero s)
    rw [roots_mul hprod_ne, roots_one_sub_C_mul_X a, ih, Multiset.singleton_add]

/-- Two rank-`n` Satake parameters have the same inverse local Euler polynomial if and only if they
are equal. -/
theorem eulerPolynomial_inj {n : ℕ} {a b : SatakeParameter n} :
    a.eulerPolynomial = b.eulerPolynomial ↔ a = b := by
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ rfl⟩
  have hr : a.eulerPolynomial.roots = b.eulerPolynomial.roots := congrArg Polynomial.roots h
  unfold eulerPolynomial eigenvalues at hr
  rw [roots_eulerProd, roots_eulerProd] at hr
  refine Multiset.map_injective (fun x y hxy => ?_) hr
  exact Units.ext (inv_injective hxy)

end SatakeParameter

end

end TruthMines.Core.NumberTheory.Automorphic
