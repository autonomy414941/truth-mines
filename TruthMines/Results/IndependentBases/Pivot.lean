module

public import TruthMines.Results.IndependentBases.Grid

/-!
# Changing the distinguished corner at infinity

Subtract the coordinate of the origin from each other coordinate.
The resulting forms have size at most the corresponding positive
monomial, except at the origin where the upper corner pays the cost.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open LacunarySeries Core.NumberTheory.Transcendence.CurvePeriods

namespace Grid

section
variable {I F : Type} [Field F] [Fintype I]

def pivot (o i j : I) : F :=
  (if i = j then 1 else 0) - (if i ≠ o ∧ o = j then 1 else 0)

theorem pivot_independent (o : I) : LinearIndependent F (pivot (F := F) o) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  have he (j : I) (hj : j ≠ o) : g j = 0 := by
    have hh := congrFun h j
    simpa [pivot,Finset.sum_apply,hj.symm] using hh
  intro i
  by_cases hi : i = o
  · subst i
    rw [Finset.sum_eq_single o (fun j _ hj => by rw [he j hj,zero_smul]) (by simp)] at h
    simpa [pivot] using congrFun h o
  exact he i hi

theorem pivot_apply (o i : I) (x : I → F) :
    ∑ j, pivot o i j * x j = if i = o then x i else x i - x o := by
  by_cases h : i = o
  · subst i
    simp [pivot]
  · simp [pivot,h,sub_mul,Finset.sum_sub_distrib]

end

variable {D : ℕ} {x y : ℚ}

def origin (hD : 0 < D) : Index D :=
  ⟨(0,0),by
    intro he
    have hh := congrArg (fun i : Square D => i.1.val) he
    simp [corner] at hh
    omega⟩

theorem origin_value (hD : 0 < D) (x y : ℚ) :
    monomial x y (origin hD).val = 1 := by simp [monomial,origin]

theorem one_le_value (hx : 1 ≤ (x:ℝ)) (hy : 1 ≤ (y:ℝ)) (i : Square D) :
    1 ≤ ((monomial x y i : ℚ) : ℝ) := by
  rw [monomial,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ hy)

theorem real_value {z : ℚ} (hz : 1 ≤ (z:ℝ)) : realPlace.abv z = (z:ℝ) := by
  rw [real_abv,eq_ratCast,Real.norm_of_nonneg (zero_le_one.trans hz)]

theorem pivot_bound {F : Type} [NormedField F] (σ : ℚ →+* F)
    (hσ : ∀ z, ‖σ z‖ = realPlace.abv z) (hD : 0 < D)
    (hx : 1 ≤ (x:ℝ)) (hy : 1 ≤ (y:ℝ)) (i : Index D) :
    ‖∑ j, pivot (origin hD) i j * σ (point x y j)‖ ≤
      realPlace.abv (monomial x y (if i = origin hD then corner D else i.val)) := by
  have h (z : ℚ) (hz : 1 ≤ (z:ℝ)) : ‖σ (z-1)‖ ≤ realPlace.abv z := by
    rw [hσ,real_value hz,real_abv,eq_ratCast,Rat.cast_sub,Rat.cast_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hz)]
    exact sub_le_self _ zero_le_one
  rw [pivot_apply (x := fun j => σ (point x y j))]
  by_cases hi : i = origin hD
  · rw [ite_eq_left hi,ite_eq_left hi,hi,point,origin_value,← neg_sub,map_neg,norm_neg]
    exact h _ (one_le_value hx hy _)
  · rw [ite_eq_right hi,ite_eq_right hi,← map_sub,point,point,origin_value,sub_sub_sub_cancel_right]
    exact h _ (one_le_value hx hy _)

end Grid

end TruthMines.IndependentBases
