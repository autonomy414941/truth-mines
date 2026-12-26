module

public import TruthMines.Results.LinearUniformity.Statement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Binary Fourier tests on constant fibers -/

@[expose] public section

noncomputable section
open Module Finset
open scoped Classical

namespace TruthMines.Results.LinearUniformity

def sgn (x : F) : ℝ := if x = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma abs_sgn (x : F) : |sgn x| = 1 := by unfold sgn; split <;> simp
lemma sgn_add (x y : F) : sgn (x+y) = sgn x * sgn y := by
  have h (z : F) : z = 0 ∨ z = 1 := by revert z; decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [sgn, show (1 : F) + 1 = 0 by decide]

variable {E Y : Type} [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup Y] [Module F Y] [Fintype Y]

scoped instance linearFintype (X Z : Type) [AddCommGroup X] [Module F X] [Fintype X]
    [AddCommGroup Z] [Module F Z] [Fintype Z] : Fintype (X →ₗ[F] Z) :=
  Fintype.ofInjective (fun a : X →ₗ[F] Z => (a : X → Z)) DFunLike.coe_injective

lemma card_dual (X : Type) [AddCommGroup X] [Module F X] [Fintype X] :
    Fintype.card (X →ₗ[F] F) = Fintype.card X := by
  rw [Module.card_eq_pow_finrank (K := F), finrank_linearMap F F X F, finrank_self, mul_one]
  exact (Module.card_eq_pow_finrank (K := F)).symm

lemma ortho (y : Y) :
    ∑ a : Y →ₗ[F] F, sgn (a y) = if y = 0 then (Fintype.card Y : ℝ) else 0 := by
  by_cases hy : y = 0
  · simp [hy, card_dual]
  rw [ite_eq_right hy]
  obtain ⟨b, hb⟩ := Module.Projective.exists_dual_ne_zero F hy
  have h := Equiv.sum_comp (Equiv.addRight b) (fun a : Y →ₗ[F] F => sgn (a y))
  simp only [Equiv.coe_addRight, LinearMap.add_apply, sgn_add, show sgn (b y) = -1 from
    ite_eq_right hb, mul_neg_one, sum_neg_distrib] at h
  linarith

def coeff (f : E → ℝ) (a : E →ₗ[F] F) : ℝ :=
  (∑ x, f x * sgn (a x)) / Fintype.card E

def Uniform (f : E → ℝ) (δ : ℝ) : Prop :=
  ∀ a : E →ₗ[F] F, a ≠ 0 → |coeff f a| ≤ δ

lemma char_zero {a : E →ₗ[F] F} (ha : a ≠ 0) : ∑ x, sgn (a x) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, a y ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  have h := Equiv.sum_comp (Equiv.addRight y) (fun x => sgn (a x))
  simp only [Equiv.coe_addRight, map_add, sgn_add, show sgn (a y) = -1 from
    ite_eq_right hy, mul_neg_one, sum_neg_distrib] at h
  linarith

/-- If a projected fiber has constant value, its distance to the mean is controlled
by the number of characters of the target. -/
lemma Uniform.fiber {f : E → ℝ} {δ : ℝ} (h : Uniform f δ) (hd : 0 ≤ δ)
    (P : E →ₗ[F] Y) (hp : Function.Surjective P)
    (z : E) (b : ℝ) (hb : ∀ x, P x = P z → f x = b) :
    |coeff f 0 - b| ≤ Fintype.card Y * δ := by
  let g (x : E) := f x - b
  let u (a : Y →ₗ[F] F) := coeff g (a.comp P) * sgn (a (P z))
  have hz : ∑ a, u a = 0 := by
    unfold u coeff
    have collect (v : (Y →ₗ[F] F) → ℝ) (c : ℝ) :
        (∑ a, v a / c) = (∑ a, v a) / c := by simp only [div_eq_mul_inv, sum_mul]
    simp only [div_mul_eq_mul_div, collect, sum_mul]
    rw [sum_comm]
    suffices ∀ x : E, (∑ a : Y →ₗ[F] F, g x * sgn ((a.comp P) x) * sgn (a (P z))) = 0 by
      simp only [this, sum_const_zero, zero_div]
    intro x
    simp only [mul_assoc, LinearMap.comp_apply, ← sgn_add, ← map_add, ← mul_sum, ortho]
    split
    · rename_i he
      rw [map_add] at he
      have hh : P x = P z := by
        have hzz : P z + P z = 0 := by
          rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
        exact add_right_cancel (he.trans hzz.symm)
      simp [g, hb x hh]
    · simp
  have h0 : u 0 = coeff f 0 - b := by
    have hc : (Fintype.card E : ℝ) ≠ 0 := by positivity
    simp [u, coeff, g, sum_sub_distrib, sub_div, hc]
  have hsum : ∑ a ∈ univ.erase 0, u a = -u 0 :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ u (mem_univ _)).trans hz)
  rw [← h0, ← abs_neg, ← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => δ) ?_).trans ?_)
  · intro a ha
    have han : a.comp P ≠ 0 := by
      intro he
      apply (mem_erase.mp ha).1
      ext y
      obtain ⟨x, rfl⟩ := hp y
      exact LinearMap.congr_fun he x
    rw [show |u a| = |coeff f (a.comp P)| by
      simp only [u, abs_mul, abs_sgn, mul_one, coeff, g, sub_mul, sum_sub_distrib,
        ← mul_sum, char_zero han, mul_zero, sub_zero]]
    exact h _ han
  · rw [sum_const, nsmul_eq_mul, ← card_dual Y]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) hd

lemma Uniform.fiber_le {f : E → ℝ} {δ : ℝ} (h : Uniform f δ) (hd : 0 ≤ δ)
    (P : E →ₗ[F] Y) (z : E) (b : ℝ) (hb : ∀ x, P x = P z → f x = b) :
    |coeff f 0 - b| ≤ Fintype.card Y * δ := by
  refine (h.fiber hd P.rangeRestrict P.surjective_rangeRestrict z b
    (fun x hx => hb x (congrArg Subtype.val hx))).trans ?_
  apply mul_le_mul_of_nonneg_right _ hd
  exact_mod_cast Fintype.card_le_of_injective (Subtype.val : P.range → Y) Subtype.val_injective

end TruthMines.Results.LinearUniformity
