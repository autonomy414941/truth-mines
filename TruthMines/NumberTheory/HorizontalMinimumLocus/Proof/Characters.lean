module

public import TruthMines.NumberTheory.HorizontalMinimumLocus.Statement
import TruthMines.NumberTheory.HorizontalMinimumLocus.Proof.Residues
import TruthMines.NumberTheory.HorizontalMinimumLocus.Proof.Realization
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finite-coordinate characters and evaluation on compatible layers
-/

@[expose] public section

noncomputable section

namespace TruthMines.NumberTheory.HorizontalMinimumLocus

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

variable {m : ℕ → ℕ} {s t : Finset ℕ} {χ ψ : Character p m}

theorem on_one (s : Finset ℕ) : OnCoords (1 : Character p m) s := fun _ ↦ rfl

theorem OnCoords.mono (h : OnCoords χ s) (hs : s ⊆ t) : OnCoords χ t := by
  intro x
  have e : project p m s (project p m t x) = project p m s x := by
    funext i
    by_cases hi : i ∈ s
    · simp [project, hi, hs hi]
    · simp [project, hi]
  rw [← h (project p m t x), e, h]

theorem OnCoords.mul (h : OnCoords χ s) (h' : OnCoords ψ s) : OnCoords (χ * ψ) s := by
  intro x
  simp only [AddChar.mul_apply, h x, h' x]

theorem OnCoords.pow (h : OnCoords χ s) (n : ℕ) : OnCoords (χ^n) s := by
  intro x
  simp only [AddChar.pow_apply, h x]

theorem OnCoords.off (h : OnCoords χ s) {i : ℕ} (hi : i ∉ s) :
    χ (axis p m i) = 1 := by
  rw [← h, project_axis, ite_eq_right hi, AddChar.map_zero_eq_one]

theorem evaluation_sum (χ : Character p m) (z : GroupRing p m) :
    evaluate χ z = ∑ x ∈ z.coeff.support, scalars p (z.coeff x) * χ x := by
  conv_lhs => rw [← z.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, evaluate_single]

private theorem pullback (h : OnCoords χ s) (z : GroupRing p m) :
    evaluate χ (AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s) z) =
      evaluate χ z := by
  rw [← z.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, evaluate_single, h _]

theorem fourier_eq (μ : Measure p m) (h : FiniteChar χ) (hs : OnCoords χ s) :
    fourier μ χ h = evaluate χ (μ.layer s) := by
  unfold fourier
  rw [← μ.compat _ _ (subset_union_left (s₁ := h.choose) (s₂ := s)),
    ← μ.compat s _ (subset_union_right (s₁ := h.choose)), pullback h.choose_spec, pullback hs]

/-- A primitive character on a single factor. -/
theorem coordinate_exists (p : ℕ) [Fact p.Prime] (m : ℕ → ℕ) (i : ℕ) :
    ∃ χ : Character p m, OnCoords χ {i} ∧
      IsPrimitiveRoot (χ (axis p m i)) (p^(m i+1)) ∧ χ ^ (p^(m i+1)) = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p^(m i+1))
  let e : Horizontal p m →+ ZMod (p^(m i+1)) := Pi.evalAddMonoidHom _ i
  let χ := (AddChar.zmodChar _ hζ.pow_eq_one).compAddMonoidHom e
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro x
    simp [χ, e, project]
  · have hh : χ (axis p m i) = ζ := by
      simpa [χ, e, axis] using AddChar.zmodChar_apply' hζ.pow_eq_one 1
    rw [hh]
    exact hζ
  · ext x
    rw [AddChar.pow_apply, AddChar.one_apply, AddChar.compAddMonoidHom_apply,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp

theorem axis_generator {i : ℕ} (hψ : IsPrimitiveRoot (ψ (axis p m i)) (p^(m i+1)))
    {n : ℕ} (hn : ¬p ∣ n) (h : χ (axis p m i) = 1) : full (ψ^n * χ) i = 1 := by
  unfold full
  rw [AddChar.mul_apply, h, mul_one, AddChar.pow_apply, ← pow_mul, Nat.mul_comm n]
  have hp := pow_pos (Fact.out : p.Prime).pos (m i)
  have he : ¬ ψ (axis p m i) ^ (p ^ m i * n) = 1 := by
    rw [hψ.pow_eq_one_iff_dvd, pow_succ, Nat.mul_dvd_mul_iff_left hp]
    exact hn
  exact ite_eq_right he

end TruthMines.NumberTheory.HorizontalMinimumLocus
