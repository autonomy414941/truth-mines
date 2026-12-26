module

public import TruthMines.Results.Estimation.Model
public import TruthMines.Results.Estimation.Orbits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting the directional derivatives

For a smooth multiplier a in a finite-dimensional algebra, its orbit
under repeated commutation with the diffusion has finite span.
Test the orbit with powers of commutation with a linear function.
The test function need not belong to the algebra. The leading
coefficient is the factorial times the corresponding directional
derivative. This proves eventual vanishing without an order assumption. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {L : Op V}

theorem Euclidean.first (hL : Euclidean L) (v : Space V) (a : Smooth V) :
    ⁅⁅L, mult (linear v)⁆, mult a⁆ = mult (D v a) := by
  rw [hL, gamma_linear]

theorem Euclidean.scalar (hL : Euclidean L) (v : Space V) :
    ⁅mult (linear v), ⁅mult (linear v), L⁆⁆ = ⟪v, v⟫ • 1 := by
  rw [← lie_skew (mult (linear v)) L, lie_neg, lie_skew, hL.first, D_linear, mult_const]

private theorem highest (hL : Euclidean L) (g : Smooth V) (v : Space V) (k : ℕ) :
    (ad ℝ _ (-mult (linear v)) ^ k) ((ad ℝ _ L ^ k) (mult g)) =
      (k.factorial : ℝ) • mult ((D v ^ k) g) := by
  have hc : ∀ a : Op V, ⁅⁅-mult (linear v), ⁅-mult (linear v), L⁆⁆, a⁆ = 0 := by
    intro a
    rw [neg_lie (mult (linear v)) L, lie_neg, neg_lie (mult (linear v)), neg_neg,
      hL.scalar, central]
  let X := -mult (linear v)
  have he : ⁅X, L⁆ = ⁅L, mult (linear v)⁆ := by rw [show X = _ from rfl, neg_lie, lie_skew]
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : (ad ℝ _ X ^ (k + 1)) ((ad ℝ _ L ^ k) (mult g)) = 0 := by
      unfold X
      rw [pow_succ', End.mul_apply, ih, ad_apply, neg_lie, lie_smul, mult_commute,
        smul_zero, neg_zero]
    rw [pow_succ' (ad ℝ _ L), End.mul_apply (ad ℝ _ L), ad_apply, lower_commutator _ _ hc,
      hz, lie_zero, zero_add, ih, lie_smul, he, hL.first, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ' (D v), End.mul_apply]

theorem Euclidean.eventual_zero (hL : Euclidean L) {E : Operators V}
    [FiniteDimensional ℝ E] (hl : L ∈ E) {f : Smooth V} (hf : mult f ∈ E) (v : Space V) :
    ∃ k : ℕ, (D v ^ k) f = 0 := by
  have ha (k : ℕ) : (ad ℝ _ L ^ k) (mult f) ∈ E := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', End.mul_apply, ad_apply]
      exact E.lie_mem hl ih
  let X := ad ℝ _ (-mult (linear v))
  let a : ℕ → E := fun k => ⟨_, ha k⟩
  let p : ℕ → E →ₗ[ℝ] Op V := fun k => (X ^ k) ∘ₗ E.incl.toLinearMap
  have hu (k : ℕ) : p k (a k) = (k.factorial : ℝ) • mult ((D v ^ k) f) :=
    highest hL f v k
  have hv (i j : ℕ) (hij : i < j) : p j (a i) = 0 := by
    have hz : X (p i (a i)) = 0 := by
      rw [hu]
      unfold X
      rw [ad_apply, neg_lie, lie_smul, mult_commute,
        smul_zero, neg_zero]
    change (X ^ j) (a i).val = 0
    rw [show j = (j - (i + 1)) + (i + 1) by omega, pow_add, pow_succ' X, End.mul_apply,
      End.mul_apply]
    change (X ^ (j - (i + 1))) (X (p i (a i))) = 0
    rw [hz, map_zero]
  obtain ⟨k, hk⟩ := finite_orbit a p hv
  rw [hu] at hk
  have hn : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  exact ⟨k, mult_injective (((smul_eq_zero.mp hk).resolve_left hn).trans mult_zero.symm)⟩

end TruthMines.Results.Estimation
