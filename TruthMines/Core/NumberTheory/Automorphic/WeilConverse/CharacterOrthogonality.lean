module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The residual constant for primitive twists at a prime conductor -/

@[expose] public section
noncomputable section
open Complex Finset
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

/-- At a prime conductor every nonprincipal character is primitive. -/
theorem primitive_of_prime_nonprincipal {q : ℕ} [Fact q.Prime]
    {ψ : DirichletCharacter ℂ q} (h : ψ ≠ 1) : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  exact ((Nat.dvd_prime (Fact.out : q.Prime)).mp ψ.conductor_dvd_level).resolve_left
    (fun e => h (ψ.eq_one_iff_conductor_eq_one.mpr e))

/-- Multiplicative Fourier inversion leaves only the principal component when all other
character sums vanish. The conclusion holds for every unit residue. -/
theorem only_principal_survives {q : ℕ} [NeZero q] (D : ZMod q → ℂ)
    (H : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∑ v : ZMod q, ψ v * D v = 0)
    {u : ZMod q} (hu : IsUnit u) :
    (q.totient : ℂ) * D u = ∑ v : ZMod q, (1 : DirichletCharacter ℂ q) v * D v := by
  classical
  have e (v : ZMod q) := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu v
  have hinv : IsUnit u⁻¹ := by
    obtain ⟨u, rfl⟩ := hu
    simp
  calc
    _ = ∑ v : ZMod q, (if u = v then (q.totient : ℂ) else 0) * D v := by simp
    _ = ∑ v : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ψ u⁻¹ * (ψ v * D v) := by
      refine sum_congr rfl fun v _ => ?_
      rw [← e v, Finset.sum_mul]
      simp [mul_assoc]
    _ = ∑ ψ : DirichletCharacter ℂ q, ψ u⁻¹ * ∑ v : ZMod q, ψ v * D v := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
      · simp [MulChar.one_apply, hinv]
      · intro ψ _ hψ
        rw [H ψ hψ, mul_zero]
      · simp

/-- Equality of unit components, rather than a false conclusion that all components
already vanish. The final constant must still be removed by Weil's elliptic step. -/
theorem prime_residue_discrepancies_equal {q : ℕ} [Fact q.Prime] (D : ZMod q → ℂ)
    (H : ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive → ∑ v : ZMod q, ψ v * D v = 0)
    {u v : ZMod q} (hu : IsUnit u) (hv : IsUnit v) : D u = D v := by
  have h (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :=
    H ψ (primitive_of_prime_nonprincipal hψ)
  have E := (only_principal_survives D h hu).trans (only_principal_survives D h hv).symm
  have hpos : 0 < q.totient := Nat.totient_pos.mpr (Fact.out : q.Prime).pos
  exact mul_left_cancel₀ (by exact_mod_cast hpos.ne' : (q.totient : ℂ) ≠ 0) E

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
