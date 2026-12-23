module

public import TruthMines.HodgeChernLifting.Periods
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Leading Chern equations under arbitrary local specialization

Scale by a common factor of the obstruction coordinates over a domain.
Only its image in the trace target needs to be cancellable. In particular
no flatness of the source algebra over the parameter ring is used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open scoped TensorProduct
open Polynomial

variable {A B D R : Type*} [CommRing A] [CommRing B] [CommRing D] [Ring R]
variable [Algebra A R] [Algebra A B] [Algebra A D]

/-- Scalar extension of a linear trace. -/
def extendTrace (B : Type*) [CommRing B] [Algebra A B] (τ : R →ₗ[A] A) :
    B ⊗[A] R →ₗ[B] B :=
  (Algebra.TensorProduct.rid A B B).toLinearMap.comp (τ.baseChange B)

@[simp] theorem extendTrace_tmul (τ : R →ₗ[A] A) (x : B) (q : R) :
    extendTrace B τ (x ⊗ₜ[A] q) = x * algebraMap A B (τ q) := by
  change Algebra.TensorProduct.rid A B B (τ.baseChange B (x ⊗ₜ[A] q)) = _
  rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

/-- The degree restrictions on all powers, with ordered products. -/
def ChernEquations (τ : R →ₗ[A] A) (f b c : R) : Prop :=
  ∀ j k : ℕ, k < j → τ ((total f b c ^ j).coeff k) = 0

theorem chernEquations_of_dvd (τ : R →ₗ[A] A) (f b c : R)
    (h : ∀ j : ℕ, X ^ j ∣ onCoeffs τ.toAddMonoidHom (total f b c ^ j)) :
    ChernEquations τ f b c := by
  intro j k hk
  obtain ⟨q, hq⟩ := h j
  have he := congrArg (fun p => coeff p k) hq
  rw [coeff_onCoeffs, coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hk)] at he
  exact he

omit [Algebra A B] in
theorem ChernEquations.map {S : Type*} [Ring S] [Algebra B S]
    {τ : R →ₗ[A] A} {f b c : R} (h : ChernEquations τ f b c)
    (σ : S →ₗ[B] B) (φ : R →+* S) (g : A →+* B)
    (hcomp : ∀ x, σ (φ x) = g (τ x)) :
    ChernEquations σ (φ f) (φ b) (φ c) := by
  intro j k hk
  have he : (total (φ f) (φ b) (φ c) ^ j).coeff k = φ ((total f b c ^ j).coeff k) := by
    rw [← coeff_map, ← coe_mapRingHom]
    simp only [map_pow, total, map_add, map_mul, coe_mapRingHom, map_C, map_X]
  rw [he, hcomp, h j k hk, map_zero]

/-- Dividing the curvature and rescaling the marker preserves all
low-degree vanishings. The highest curvature component acquires a
factor of s. -/
theorem ChernEquations.divide [IsDomain A] {τ : R →ₗ[A] A} {z b c : R}
    {s : A} (hs : s ≠ 0) (h : ChernEquations τ (s • z) b c) :
    ChernEquations τ z b (s • c) := by
  intro j k hk
  have he := congrArg τ (leading_comparison (algebraMap A R s)
    (fun x => (Algebra.commutes s x).symm) k j z b c)
  rw [← map_pow, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def,
    ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, h j k hk,
    smul_zero, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hs)

variable {ι : Type*} [Fintype ι]

/-- A vector of obstruction representatives with scalar coordinates
in an arbitrary algebra over the deformation base. -/
def combination (q : ι → R) (y : ι → B) : B ⊗[A] R := ∑ i, y i ⊗ₜ[A] q i

theorem combination_divide {s : B} {a : ι → A} {y : ι → B} (q : ι → R)
    (hay : ∀ i, algebraMap A B (a i) = s * y i) :
    (1 : B) ⊗ₜ[A] (∑ i, a i • q i) = s • combination (A := A) q y := by
  rw [TensorProduct.tmul_sum, combination, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hay, TensorProduct.smul_tmul',
    smul_eq_mul]

/-- Normalize the obstruction coordinates over a domain, and reduce to
a fibre in which their common factor vanishes. -/
theorem ChernEquations.specialize [IsDomain B] {a : ι → A} {q : ι → R}
    {τ : R →ₗ[A] A} {b c : R} (h : ChernEquations τ (∑ i, a i • q i) b c)
    {s : B} (hs : s ≠ 0) {y : ι → B} (hy : ∀ i, algebraMap A B (a i) = s * y i)
    (ρ : B →ₐ[A] D) (hρ : ρ s = 0) :
    ChernEquations (extendTrace D τ) (combination (A := A) q (fun i => ρ (y i)))
      (1 ⊗ₜ[A] b) 0 := by
  have hh := h.map (extendTrace B τ) Algebra.TensorProduct.includeRight.toRingHom
    (algebraMap A B) (by intro x; simp)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.includeRight_apply, combination_divide q hy] at hh
  let φ : B ⊗[A] R →ₐ[A] D ⊗[A] R := Algebra.TensorProduct.map ρ (AlgHom.id A R)
  have hcomm (x : B ⊗[A] R) : extendTrace D τ (φ x) = ρ (extendTrace B τ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x r => simp [φ, Algebra.TensorProduct.map_tmul]
    | add x z hx hz => simp only [map_add, hx, hz]
  have hd := (hh.divide hs).map (extendTrace D τ) φ.toRingHom ρ.toRingHom hcomm
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φ, combination, map_sum,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one, hρ, TensorProduct.zero_tmul] using hd

end TruthMines.HodgeChernLifting
