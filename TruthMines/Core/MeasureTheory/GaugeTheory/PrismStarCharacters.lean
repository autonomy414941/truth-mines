module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring

/-!
# Local signs for overlapping plaquette masks

Products of the signs keep track of the parity on each incidence.
For the extra occupancy test the first color must be absent in
every factor, even if all its multiplicities would cancel in parity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar

variable {ι κ τ : Type*} [Fintype ι]

def character (s : ι → Bool) (m : ι → ℕ) : ℝ :=
  ∏ i, if s i then (-1:ℝ)^(m i) else 1

theorem character_add (s : ι → Bool) (m n : ι → ℕ) :
    character s (m+n) = character s m * character s n := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  split <;> simp

theorem character_factors (s : ι → Bool) (u : Finset τ) (m : τ → ι → ℕ) :
    character s (∑ j ∈ u, m j) = ∏ j ∈ u, character s (m j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [character]
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj, character_add, ih, Finset.prod_insert hj]

variable [DecidableEq ι]

theorem even_test (m : ι → ℕ) :
    ∑ s, character s m = if ∀ i, Even (m i) then (2:ℝ)^Fintype.card ι else 0 := by
  let f (i : ι) (b : Bool) := if b then (-1:ℝ)^(m i) else 1
  change (∑ s : ι → Bool, ∏ i, f i (s i)) = _
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  split
  · next h =>
      have hf (i : ι) : ∑ b, f i b = 2 := by
        simp [f,(h i).neg_one_pow,one_add_one_eq_two]
      simp only [hf, Finset.prod_const, Finset.card_univ]
  · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hodd : Odd (m i) := Nat.not_even_iff_odd.mp hi
      simp [f,hodd.neg_one_pow]

theorem even_factors (u : Finset τ) (m : τ → ι → ℕ) :
    (∑ s, ∏ j ∈ u, character s (m j)) =
      if ∀ i, Even (∑ j ∈ u, m j i) then (2:ℝ)^Fintype.card ι else 0 := by
  simp only [← character_factors, even_test, Finset.sum_apply]

theorem retained_factors (u : Finset τ) (emptyA : τ → Prop) [DecidablePred emptyA]
    (m : τ → ι → ℕ) :
    (∑ s, ∏ j ∈ u, if emptyA j then character s (m j) else 0) =
      if (∀ j ∈ u, emptyA j) ∧ (∀ i, Even (∑ j ∈ u, m j i)) then
        (2:ℝ)^Fintype.card ι else 0 := by
  by_cases h : ∀ j ∈ u, emptyA j
  · have he (s : ι → Bool) :
        (∏ j ∈ u, if emptyA j then character s (m j) else 0) =
        ∏ j ∈ u, character s (m j) :=
      Finset.prod_congr rfl fun j hj => ite_eq_left (h j hj)
    simp only [he,even_factors]
    split
    · next heven => exact (ite_eq_left ⟨h,heven⟩).symm
    · next hodd => exact (ite_eq_right (fun t => hodd t.2)).symm
  · rw [ite_eq_right (fun t => h t.1)]
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hmem,hne⟩ := not_imp.mp hj
    exact Finset.sum_eq_zero fun s _ => Finset.prod_eq_zero hmem (ite_eq_right hne)

theorem union_moments [Fintype κ] (occupied : κ → ℝ) :
    let U := ∑ i, occupied i
    let V := (Fintype.card κ:ℝ)
    U^2 = V^2 - 2*V*(∑ i, (1-occupied i)) +
      ∑ i, ∑ j, (1-occupied i)*(1-occupied j) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar
