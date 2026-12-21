module

import Mathlib.Tactic.Linarith
public import TruthMines.TridiscGrowth.Model
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Extraction of a sum of coefficients
-/

@[expose] public section

noncomputable section

namespace TruthMines.TridiscGrowth

open Finset
open scoped Classical

/-- Ordinary substitution in a scalar polynomial, with factors in coordinate order.
The order is immaterial for the pairwise commuting triples used below. -/
def opEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Fin 3 → E →L[ℂ] E) (p : MvPolynomial (Fin 3) ℂ) : E →L[ℂ] E :=
  ∑ d ∈ p.support, p.coeff d • (T 0 ^ d 0 * T 1 ^ d 1 * T 2 ^ d 2)

abbrev Poly := MvPolynomial Axis ℂ

def index (v : Point) : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm v

@[simp] lemma index_apply (v : Point) (a : Axis) : index v a = v a := rfl

lemma index_injective : Function.Injective index :=
  Finsupp.equivFunOnFinite.symm.injective

def array (p : Poly) : Coeff := fun v => p.coeff (index v)
def selected (m : ℕ) (p : Poly) : ℂ := ∑ j : Leaf m, array p (tip j)

def pulse : Coeff := fun v => if v = 0 then 1 else 0

lemma move_pulse (d v : Point) : move d pulse v = if v = d then 1 else 0 := by
  rw [move_apply]
  by_cases h : d ≤ v
  · have he : v - d = 0 ↔ v = d := by
      rw [tsub_eq_zero_iff_le]
      exact ⟨fun g => le_antisymm g h, fun g => g.le⟩
    simp [h, pulse, he]
  · have hn : v ≠ d := fun he => h he.ge
    simp [h, hn]

lemma array_eq_sum (p : Poly) :
    array p = ∑ d ∈ p.support, p.coeff d • move (d : Point) pulse := by
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, move_pulse, mul_ite, mul_one, mul_zero]
  have he (d : Axis →₀ ℕ) : v = (d : Point) ↔ d = index v := by
    constructor
    · rintro rfl
      exact Finsupp.ext fun _ => rfl
    · rintro rfl
      rfl
  simp only [he, sum_ite_eq']
  unfold array
  split
  · rfl
  · next h => exact (not_not.mp (mt (MvPolynomial.mem_support_iff.mpr) h))

lemma eval_pack (m : ℕ) (p : Poly) :
    opEval (triple m) p (pack m pulse) = pack m (array p) := by
  rw [array_eq_sum, map_sum]
  unfold opEval
  rw [_root_.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [map_smul, smul_apply]
  exact congrArg (p.coeff d • ·) (triple_monomial m d pulse)

lemma pulse_norm (m : ℕ) : ‖pack m pulse‖ ^ 2 = weight m 0 := by
  have he (r : Point) : hankel m pulse r = 0 := by
    rw [hankel_apply]
    refine sum_eq_zero fun j _ => ?_
    unfold readSite
    split
    · next h =>
      have hn : tip j - r ≠ 0 := fun h₀ => not_active_zero j (h₀ ▸ h.2)
      simp [pulse, hn]
    · rfl
  rw [pack_norm]
  unfold energy input output
  simp [he, pulse, apply_ite (fun x : ℂ => ‖x‖), ite_pow, mul_ite]

lemma selected_le (m : ℕ) (p : Poly) :
    ‖selected m p‖ ≤ ‖opEval (triple m) p‖ * weight m 0 := by
  have hw := weight_pos m 0
  have h : ‖selected m p‖ ^ 2 / weight m 0 ≤ ‖pack m (array p)‖ ^ 2 := by
    rw [pack_norm]
    have h₀ := single_le_sum (f := output m (array p))
      (fun r _ => output_nonneg m (array p) r) (zero_in_box m)
    have h' : output m (array p) 0 = ‖selected m p‖ ^ 2 / weight m 0 := by
      rw [output, hankel_zero]
      rfl
    rw [← h']
    exact h₀.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => input_nonneg _ _ _))
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ ‖pack m (array p)‖ ^ 2 * weight m 0 := (div_le_iff₀ hw).mp h
    _ ≤ (‖opEval (triple m) p‖ * ‖pack m pulse‖) ^ 2 * weight m 0 := by
      rw [← eval_pack]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2) hw.le
    _ = _ := by rw [mul_pow, pulse_norm]; ring

end TruthMines.TridiscGrowth
