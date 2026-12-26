module

public import TruthMines.Results.GaussianPeriods.DepthOne
import Mathlib.Data.Nat.Choose.Basic

/-!
# Divided powers of the Betti variable

For any 2-adically integral Betti series, the coefficient of XᵈY
after comparison belongs to τᵈ⁺¹/d! times the 2-adic integers.
Decomposition by the first letter makes the recursion triangular.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor
open TruthMines.Results.DeligneEulerSums

def unitAt (d : ℕ) : ℂ := period^(d+1) / d.factorial

theorem factorial_ne (d : ℕ) : (d.factorial : ℂ) ≠ 0 :=
  by exact_mod_cast d.factorial_ne_zero

theorem unitAt_ne (d : ℕ) : unitAt d ≠ 0 :=
  div_ne_zero (pow_ne_zero _ period_ne) (factorial_ne d)

theorem binomial {i d : ℕ} (hi : i ≤ d) :
    period^i / (i.factorial : ℂ) * unitAt (d-i) = unitAt d * (d.choose i : ℂ) := by
  have he : (d.choose i : ℂ) * i.factorial * (d-i).factorial = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  unfold unitAt
  rw [div_mul_div_comm, ← pow_add, show i+(d-i+1) = d+1 by omega]
  have hi' := factorial_ne i
  have hd := factorial_ne d
  have hj := factorial_ne (d-i)
  field_simp
  rw [← he]
  ring

theorem mul_sum {I : Type*} (S : Finset I) (f : I → ℂ) (a : ℂ)
    (h : ∀ i ∈ S, Multiple a (f i)) : Multiple a (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Multiple.zero a
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem mul_trans {a b x : ℂ} (h : Multiple a b) (g : Multiple b x) : Multiple a x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := g
  exact ⟨k*l,by rw [map_mul, mul_assoc]⟩

theorem choose_term {i d : ℕ} (hi : i ≤ d) {x : ℂ} (hx : Multiple (unitAt (d-i)) x) :
    Multiple (unitAt d) (period^i / (i.factorial : ℂ) * x) := by
  apply mul_trans _ ((Multiple.self _).mul hx)
  exact ⟨d.choose i, by rw [map_natCast, binomial hi]⟩

variable {A : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} (r : Actor A Γ reflFlag)

theorem psiX (i : ℕ) (hi : i ≠ 0) :
    r.ψ (X false) (runX i) = period ^ i / (i.factorial : ℂ) := by
  have h := r.ψ_X
  rw [map_add, map_one] at h
  rw [eq_sub_of_add_eq' h, Series.sub_apply, exp, univariate_smul_X_apply, runX_length]
  simp [runX, hi, Bound.top_allows, div_eq_mul_inv, mul_comm]

theorem psiX_zero (d : ℕ) : r.ψ (X false) (oneY d) = 0 := by
  have h := r.ψ_X
  rw [map_add, map_one] at h
  have he : List.replicate (oneY d).length false ≠ oneY d := by
    intro e
    have := congrArg (List.count true) e
    change (runX _).count true = _ at this
    simp at this
  rw [eq_sub_of_add_eq' h, Series.sub_apply, exp, univariate_smul_X_apply]
  rw [ite_eq_right (fun e => he e.1)]
  simp

theorem psiY_zero (i : ℕ) : r.ψ (X true) (runX i) = 0 := by
  have h := (r.twistBase.no_conjugation.mono (by decide : 1 ≤ 2)).add (expY_depth period)
  rw [sub_add_cancel] at h
  exact h _ trivial (show (runX i).count true < 1 by simp)

theorem psiY (d : ℕ) :
    r.ψ (X true) (oneY d) = if d = 0 then period else 0 := by
  have h := r.twistBase.no_conjugation (oneY d) trivial (show (oneY d).count true < 2 by simp)
  rw [Series.sub_apply, sub_eq_zero] at h
  rw [h, Series.sub_apply]
  cases d with
  | zero => simp [oneY, runX]
  | succ d =>
    have he : List.replicate (oneY (d+1)).length true ≠ oneY (d+1) := by
      simp [oneY, runX, List.replicate_succ]
    rw [exp, univariate_smul_X_apply]
    rw [ite_eq_right (fun e => he e.1)]
    simp

theorem psi_rec (f : Series₂) (d : ℕ) :
    r.ψ f (oneY d) =
      (∑ i ∈ Finset.range (d+1), r.ψ (X false) (runX i) *
        r.ψ (tail false f) (oneY (d-i))) + (if d = 0 then period else 0) * f [true] := by
  have h := congrArg r.ψ (Series.split_tail f)
  rw [Fintype.sum_bool, map_add, map_add, map_mul, map_mul, alg_const] at h
  conv_lhs => rw [← h]
  rw [Series.add_apply, Series.const_apply, ite_eq_right (oneY_ne_nil _), zero_add,
    Series.add_apply, conv, conv, psiX_zero, zero_mul, add_zero, psiY, r.aug_ψ,
    aug_apply, tail_apply]
  simp only [psiY_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [add_comm]


theorem psi_start (f : Series₂) : r.ψ f (oneY 0) = period * f [true] := by
  rw [psi_rec]
  have h : r.ψ (X false) (runX 0) = 0 := by
    change aug (r.ψ (X false)) = 0
    rw [r.aug_ψ, aug_X]
  simp [h]

theorem psi_integral (d : ℕ) (f : Series₂) (hi : ∀ w, Multiple 1 (f w)) :
    Multiple (unitAt d) (r.ψ f (oneY d)) := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      rw [psi_start]
      simpa [unitAt] using (Multiple.self period).mul (hi [true])
    rw [psi_rec, ite_eq_right hz, zero_mul, add_zero]
    apply mul_sum
    intro i hi'
    by_cases hi0 : i = 0
    · subst i
      have h : r.ψ (X false) (runX 0) = 0 := by
        change aug (r.ψ (X false)) = 0
        rw [r.aug_ψ, aug_X]
      rw [h, zero_mul]
      exact Multiple.zero _
    rw [psiX _ _ hi0]
    apply choose_term (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))
    exact ih _ (by omega) _ fun w => by rw [tail_apply]; exact hi _

end TruthMines.Results.GaussianPeriods
