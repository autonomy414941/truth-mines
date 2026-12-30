module

public import TruthMines.Results.BigDivisorKernel.Statement
import TruthMines.Results.BigDivisorKernel.Parameters
import TruthMines.Results.BigDivisorKernel.Radical
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.NormNum

/-! A radical line projects to the prescribed line including in the isotropic case. -/

public section

namespace TruthMines.Results.BigDivisorKernel

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {ι : Type*} [Fintype ι] {n : ℕ}


lemma regular_lifts (n : ℕ) {z : V} {f : V →ₗ[ℚ] ℚ} (hn : f z ≠ 0) :
    ∃ (m : ℕ) (x : Fin m → ℚ), (∀ i, 0 < x i) ∧
      ∀ c : ℚ, ∃! y, Kernel n x z f (c • z) y := by
  obtain ⟨m, x, a, ha, ha', hx, he⟩ := sum_parameters n (f z)⁻¹
  have hh : ∀ i, x i ≠ 1 := by
    intro i
    rcases hx i with h | h <;> rw [h]
    · norm_num
    · exact ha'.ne
  refine ⟨m, x, fun i => ?_, fun c => unique_column hh ?_⟩
  · rcases hx i with h | h <;> rw [h]
    · norm_num
    · exact ha
  · rw [map_smul, smul_eq_mul, he, mul_left_comm, inv_mul_cancel₀ hn, mul_one]

lemma pole_lifts (n : ℕ) {z : V} {f : V →ₗ[ℚ] ℚ} (hz : z ≠ 0) (hf : f z = 0)
    (c : ℚ) : ∃! y : Fin 1 → ℕ → ℚ, Kernel n (fun _ => 1) z f (c • z) y := by
  refine ⟨fun _ => column n 1 c, (single_pole n _ _ _ _).mpr
    ⟨c, by rw [hf, mul_zero], rfl, fun _ => rfl⟩, ?_⟩
  intro y hy
  obtain ⟨b, _, he, h⟩ := (single_pole n _ _ _ _).mp hy
  have : c = b := smul_left_injective ℚ hz he
  subst b
  exact funext h

lemma all_lifts (n : ℕ) (z : V) (f : V →ₗ[ℚ] ℚ) (hz : z ≠ 0) :
    ∃ (m : ℕ) (x : Fin m → ℚ), (∀ i, 0 < x i) ∧
      ∀ c : ℚ, ∃! y, Kernel n x z f (c • z) y := by
  by_cases hf : f z = 0
  · exact ⟨1, fun _ => 1, fun _ => zero_lt_one, pole_lifts n hz hf⟩
  · exact regular_lifts n hf

lemma Kernel.unique_scalar {x : ι → ℚ} {z v : V} {f : V →ₗ[ℚ] ℚ}
    {y : ι → ℕ → ℚ} (h : Kernel n x z f v y) (hz : z ≠ 0) :
    ∃! c : ℚ, v = c • z := by
  exact ⟨_, h.1, fun _ hc => smul_left_injective ℚ hz (hc.symm.trans h.1)⟩

lemma reflect_subspace {x : ι → ℚ} {z : V} {f : V →ₗ[ℚ] ℚ}
    (hl : ∀ c : ℚ, ∃! y, Kernel n x z f (c • z) y) (S : Submodule ℚ V) :
    (∀ v y, Kernel n x z f v y → v ∈ S) ↔ z ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, _⟩ := hl 1
    simpa using h _ y hy
  · intro hz v y h
    rw [h.1]
    exact S.smul_mem _ hz

end TruthMines.Results.BigDivisorKernel
