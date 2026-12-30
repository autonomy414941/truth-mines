module

public import TruthMines.Results.PinchedKernel.Statement
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Excluding degenerate parameters of linear and quadratic pencils. -/

public section

namespace TruthMines.Results.PinchedKernel

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} [Fintype ι]


/-- Reciprocals of eigenvalues suffice for all scalar pencils. -/
theorem avoid_scalar [FiniteDimensional ℚ V] (T : Module.End ℚ V) :
    ∃ E : Set ℚ, E.Finite ∧ ∀ t ∉ E, ∀ v, v = t • T v → v = 0 := by
  refine ⟨_, T.finite_hasEigenvalue.image (fun t => t⁻¹), ?_⟩
  intro t ht v he
  by_contra hv
  have h0 : t ≠ 0 := by
    rintro rfl
    exact hv (he.trans (zero_smul ℚ (T v)))
  have h : T v = t⁻¹ • v := (inv_smul_smul₀ h0 (T v)).symm.trans
    (congrArg (t⁻¹ • ·) he.symm)
  exact ht ⟨t⁻¹, Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩), inv_inv t⟩

theorem quadratic_fiber (A B C : ℚ) (h : A ≠ 0) (z : ℚ) :
    {t : ℚ | A * t^2 + B * t + C = z}.Finite := by
  by_cases h0 : ∃ t : ℚ, A * t^2 + B * t + C = z
  · obtain ⟨s, hs⟩ := h0
    refine ((Set.finite_singleton s).insert (-s - B/A)).subset ?_
    intro t ht
    change A * t^2 + B * t + C = z at ht
    have hel : (t-s) * (A * (t+s) + B) = 0 := by linear_combination ht - hs
    rcases mul_eq_zero.mp hel with he | he
    · exact Or.inr (sub_eq_zero.mp he)
    · left
      field_simp
      linarith
  · exact Set.finite_empty.subset fun t ht => (h0 ⟨t, ht⟩).elim

theorem avoid_quadratic [FiniteDimensional ℚ V] (T : Module.End ℚ V)
    (A B C : ℚ) (h : A ≠ 0) :
    ∃ E : Set ℚ, E.Finite ∧ ∀ t ∉ E, ∀ v,
      v = (A * t^2 + B * t + C) • T v → v = 0 := by
  obtain ⟨E, hf, he⟩ := avoid_scalar T
  refine ⟨_, hf.biUnion (fun z _ => quadratic_fiber A B C h z), ?_⟩
  intro t ht
  apply he
  exact fun hz => ht (Set.mem_iUnion₂.mpr ⟨_, hz, rfl⟩)

theorem avoid_both [FiniteDimensional ℚ V] (T : Module.End ℚ V) (a : ℚ) :
    ∃ E : Set ℚ, E.Finite ∧ ∀ t ∉ E, ∀ v,
      (v = (a+t) • T v → v = 0) ∧ (v = (a-t) • T v → v = 0) := by
  obtain ⟨E, hf, he⟩ := avoid_scalar T
  refine ⟨_, (hf.image fun s => s-a).union (hf.image fun s => a-s), ?_⟩
  intro t ht v
  constructor
  · exact he _ (fun h => ht (Or.inl ⟨_, h, add_sub_cancel_left a t⟩)) v
  · exact he _ (fun h => ht (Or.inr ⟨_, h, sub_sub_cancel a t⟩)) v

theorem interval_parameter (b : ℚ) (hb : 1 < b)
    (E : Set ℚ) (hE : E.Finite) (ε : ℚ) (hε : 0 < ε) :
    ∃ t ∉ E, 0 < t ∧ t < ε ∧
      |(2*b)⁻¹ + t * (1 - b⁻¹)| ≤ (2*b-2)⁻¹ ∧
      |(2*b)⁻¹ - t * b⁻¹| ≤ (2*b-2)⁻¹ := by
  have h1 : 0 < 2*b-2 := by linarith
  have h2 : 0 < b := by linarith
  have h0 : 0 < (2*b-2)⁻¹ - (2*b)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (by positivity) h1).mpr (by linarith))
  obtain ⟨t, ⟨ht, h⟩, hte⟩ :=
    (Set.Ioo_infinite (lt_min hε h0)).exists_notMem_finite hE
  have hu : b⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ hb.le)
  have h3 := (lt_min_iff.mp h).2
  have h4 : 0 ≤ t*b⁻¹ := by positivity
  have h5 : t*b⁻¹ ≤ t := mul_le_of_le_one_right ht.le hu
  have h6 : 0 < (2*b)⁻¹ := by positivity
  exact ⟨t, hte, ht, (lt_min_iff.mp h).1,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end TruthMines.Results.PinchedKernel
