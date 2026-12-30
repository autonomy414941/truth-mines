module

public import TruthMines.Results.PinchedKernel.Statement
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The two kinds of blocks in a self-product. -/

public section

namespace TruthMines.Results.PinchedKernel

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} [Fintype ι]


theorem Pure.fixed {P : Module.End ℚ V} (hP : ∀ v, P (P v) = P v)
    (hι : 2 ≤ Fintype.card ι) {x : ι → V} (hx : Pure P x) (i : ι) :
    P (x i) = x i := by
  have hn : 2 ≤ (Fintype.card ι : ℚ) := by exact_mod_cast hι
  apply smul_right_injective V (show (Fintype.card ι : ℚ) - 1 ≠ 0 by linarith)
  change ((Fintype.card ι : ℚ) - 1) • P (x i) = ((Fintype.card ι : ℚ) - 1) • x i
  rw [← P.map_smul, hx i, hP]

theorem Pure.constant {P : Module.End ℚ V} (hP : ∀ v, P (P v) = P v)
    (hι : 2 ≤ Fintype.card ι) {x : ι → V} (hx : Pure P x) :
    ∃ v, P v = v ∧ ∀ i, x i = v := by
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
  have h (i : ι) : (Fintype.card ι : ℚ) • x i = P (∑ k, x k) := by
    have he := hx i
    rw [map_sub, hx.fixed hP hι i, sub_smul, one_smul] at he
    exact sub_left_inj.mp he
  refine ⟨x j, hx.fixed hP hι j, fun i => ?_⟩
  exact smul_right_injective V (show (Fintype.card ι : ℚ) ≠ 0 by exact_mod_cast hpos.ne')
    ((h i).trans (h j).symm)

theorem pure_iff (P : Module.End ℚ V) (hP : ∀ v, P (P v) = P v)
    (hι : 2 ≤ Fintype.card ι) (x : ι → V) :
    Pure P x ↔ ∃ v, P v = v ∧ ∀ i, x i = v := by
  refine ⟨Pure.constant hP hι, ?_⟩
  rintro ⟨v, hv, he⟩ i
  simp only [he, sum_const, card_univ, map_sub, map_nsmul, hv, sub_smul,
    one_smul, Nat.cast_smul_eq_nsmul]

theorem mixed_zero [FiniteDimensional ℚ W] (T : Module.End ℚ W) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ y, Mixed k T y ↔ y = 0 := by
  have hf := T.finite_hasEigenvalue.preimage (f := fun k : ℕ => (k : ℚ) - 1)
    (by intro i _ j _ h; exact_mod_cast sub_left_inj.mp h)
  obtain ⟨n, hn⟩ := hf.bddAbove
  refine ⟨n+1, fun k hk y => ⟨?_, ?_⟩⟩
  · intro h
    by_contra hy
    have he : T.HasEigenvalue ((k : ℚ) - 1) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hy⟩)
    have : k ≤ n := hn (show k ∈ (fun k : ℕ => (k : ℚ) - 1) ⁻¹'
      {μ | T.HasEigenvalue μ} from he)
    omega
  · rintro rfl
    simp [Mixed]

end TruthMines.Results.PinchedKernel
