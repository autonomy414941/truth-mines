module

public import TruthMines.Results.PeriodReconstruction.Statement
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Completing squares inside a finite-dimensional space of multivariate forms. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

open Module

/-- Multiplication by a scalar written as a constant polynomial. -/
private theorem C_mem (U : Submodule K (MvPolynomial σ K)) {y : MvPolynomial σ K} (hy : y ∈ U) (a : K) :
    C a * y ∈ U := by
  rw [C_mul']
  exact U.smul_mem a hy

private theorem expand (U W : Submodule K (MvPolynomial σ K)) (x : σ → K) (u : MvPolynomial σ K)
    (hu : ∀ p ∈ U, p - C (eval x p) * u ∈ W) (F : MvPolynomial σ K) (hf : F ∈ U*U) :
    ∃ v ∈ W, F - (C (eval x F) * u^2 + u*v) ∈ W*W := by
  induction hf using Submodule.mul_induction_on' with
  | mem_mul_mem p hp q hq =>
    let r := p - C (eval x p) * u
    let s := q - C (eval x q) * u
    have hr : r ∈ W := hu p hp
    have hs : s ∈ W := hu q hq
    refine ⟨C (eval x p) * s + C (eval x q) * r,
      W.add_mem (C_mem W hs _) (C_mem W hr _), ?_⟩
    convert Submodule.mul_mem_mul hr hs using 1
    rw [map_mul, map_mul]
    unfold s r
    ring
  | add p _ q _ hp hq =>
    obtain ⟨v, hv, hp'⟩ := hp
    obtain ⟨w, hw, hq'⟩ := hq
    refine ⟨v+w, W.add_mem hv hw, ?_⟩
    convert (W*W).add_mem hp' hq' using 1
    rw [map_add, map_add]
    ring

private theorem complete [IsAlgClosed K] [CharZero K]
    (U : Submodule K (MvPolynomial σ K)) {F : MvPolynomial σ K} (hf : F ∈ U*U) (h0 : F ≠ 0) :
    ∃ W : Submodule K (MvPolynomial σ K), W < U ∧ ∃ z ∈ U, F-z^2 ∈ W*W := by
  obtain ⟨x, hx⟩ : ∃ x : σ → K, eval x F ≠ 0 := by
    by_contra! h
    exact h0 (MvPolynomial.funext (fun x => (h x).trans (map_zero _).symm))
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ U, eval x a ≠ 0 := by
    by_contra! h
    apply hx
    exact Submodule.mul_induction_on (C := fun p => eval x p = 0) hf
      (fun p hp q _ => by rw [map_mul, h p hp, zero_mul])
      (fun p q hp hq => by rw [map_add, hp, hq, add_zero])
  let u := C (eval x a)⁻¹ * a
  have hu : u ∈ U := C_mem U ha _
  have hux : eval x u = 1 := by simp [u, hax]
  let W := U ⊓ (aeval (R := K) x).toLinearMap.ker
  have hw (z : MvPolynomial σ K) : z ∈ W ↔ z ∈ U ∧ eval x z = 0 := by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker,
      AlgHom.toLinearMap_apply, aeval_eq_eval]
  have he : W < U := lt_of_le_not_ge inf_le_left (fun h => hax ((hw a).mp (h ha)).2)
  have hs (p : MvPolynomial σ K) (hp : p ∈ U) : p - C (eval x p) * u ∈ W := by
    refine (hw _).mpr ⟨U.sub_mem hp (C_mem U hu _), ?_⟩
    simp [hux]
  obtain ⟨v, hv, hv'⟩ := expand U W x u hs F hf
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (eval x F) (show 0 < 2 by decide)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hb
    exact hx hb.symm
  let t := (2 * b)⁻¹
  have hbt : 2 * C b * C t = (1 : MvPolynomial σ K) := by
    have h' : 2*b*t = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hb0)
    have h2 : (C (2 : K) : MvPolynomial σ K) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    simpa only [map_mul, h2, map_one] using congrArg (C (σ := σ)) h'
  have ht : C t * v ∈ W := C_mem W hv _
  refine ⟨W, he, C b * u + C t * v, U.add_mem (C_mem U hu _) (he.le ht), ?_⟩
  have hsq : (C b * u + C t * v)^2 =
      C (eval x F) * u^2 + u*v + (C t * v) * (C t * v) := by
    rw [← hb, map_pow]
    linear_combination (u*v) * hbt
  rw [hsq, ← sub_sub]
  exact (W*W).sub_mem hv' (Submodule.mul_mem_mul ht ht)

private theorem squares [CharZero K] [IsAlgClosed K] (n : ℕ)
    (U : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U] (hd : finrank K U ≤ n)
    (F : MvPolynomial σ K) (h : F ∈ U*U) :
    ∃ z : Fin n → MvPolynomial σ K, (∀ i, z i ∈ U) ∧ F = ∑ i, (z i)^2 := by
  induction n generalizing U F with
  | zero =>
    have hu : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    have hf : F = 0 := by simpa [hu] using h
    exact ⟨0, by simp, by simp [hf]⟩
  | succ n ih =>
    by_cases h0 : F = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    obtain ⟨W, hw, z, hz, hr⟩ := complete U h h0
    have : FiniteDimensional K W :=
      Module.Finite.of_injective (Submodule.inclusion hw.le) (Submodule.inclusion_injective hw.le)
    have hw' := Submodule.finrank_lt_finrank_of_lt hw
    obtain ⟨t, ht, hf⟩ := ih W (by omega) (F-z^2) hr
    refine ⟨Fin.cons z t, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hz
      | succ i => simpa using hw.le (ht i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hf]
      ring

/-- Over an algebraically closed field any element in U·U with
dim U ≤ 2n is a sum of n products of elements of U. -/
theorem paired_products [CharZero K] [IsAlgClosed K] (n : ℕ)
    (U : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U] (hd : finrank K U ≤ n+n)
    (F : MvPolynomial σ K) (h : F ∈ U*U) :
    ∃ x y : Fin n → MvPolynomial σ K, (∀ i, x i ∈ U) ∧ (∀ i, y i ∈ U) ∧ F = ∑ i, x i * y i := by
  obtain ⟨z, hz, hf⟩ := squares _ U hd F h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < 2 by decide)
  have he : (C a : MvPolynomial σ K)^2 = -1 := by rw [← map_pow, ha, map_neg, map_one]
  let x := fun i : Fin n => z (Fin.castAdd n i)
  let y := fun i : Fin n => z (Fin.natAdd n i)
  refine ⟨fun i => x i + C a * y i, fun i => x i - C a * y i,
    fun i => U.add_mem (hz _) (C_mem _ (hz _) _),
    fun i => U.sub_mem (hz _) (C_mem _ (hz _) _), ?_⟩
  rw [hf, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sq_sub_sq, mul_pow, he]
  change x i ^ 2 + y i ^ 2 = _
  ring

end TruthMines.Results.PeriodReconstruction
