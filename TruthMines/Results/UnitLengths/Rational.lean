module

public import TruthMines.Results.UnitLengths.Blocks
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Extracting a single rational matrix coefficient

An identity of quadratic forms on the local averages gives all the
matrix coefficients of one averaged vector. The first slot is fixed,
so averaging in the second slot changes only a common factor. At
infinity we average over identity and conjugation, allowing them to
coincide on the normal closure.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction

variable {G X Y K I : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [AddCommGroup K] [Module ℚ K] [Fintype I]

/-- Joint rational relations persist after translating the labels
and summing over the local action on the arguments. -/
def Stable (δ : I → G) (a : X → K) (b : Y → K) : Prop :=
  ∀ (f : K →ₗ[ℚ] ℚ) (g : G), ∃ f' : K →ₗ[ℚ] ℚ,
    (∀ x, f' (a x) = ∑ i, f (a (g • δ i • x))) ∧
    (∀ y, f' (b y) = ∑ i, f (b (g • δ i • y)))

lemma translated_sum (D : Subgroup G) [Fintype D] (a : X → K)
    (f : K →ₗ[ℚ] ℚ) (g : G) (F : D → K →ₗ[ℚ] ℚ)
    (hF : ∀ d : D, ∀ x, F d (a x) = f (a ((d.val*g) • x))) (x : X) :
    (∑ d, F d) (block D a x) = ∑ d : D, f (block D a (g • d.val • x)) := by
  simp only [LinearMap.sum_apply,block,map_sum,hF,mul_smul]

variable [Fintype X] [Fintype Y]

/-- Equality of the rational quadratic forms, in polarized form. -/
def Paired (a : X → K) (b : Y → K) : Prop :=
  ∀ f f' : K →ₗ[ℚ] ℚ, (fun i => f (a i)) ⬝ᵥ (fun i => f' (a i)) =
    (fun j => f (b j)) ⬝ᵥ (fun j => f' (b j))

variable [Nonempty I] [Fintype G] [IsPretransitive G X] [IsPretransitive G Y]

theorem projected_rigidity (δ : I → G) (a : X → K) (b : Y → K)
    {p : ℕ} [Fact p.Prime] (hX : Fintype.card X = p) (hY : (Fintype.card Y).Prime)
    (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (fa : ∀ i x, a (δ i • x) = a x) (fb : ∀ i y, b (δ i • y) = b y)
    (hs : Stable δ a b) (he : Paired a b) (hne : ∃ i, a i ≠ 0) :
    ∃ x : X, ∃ y : Y, stabilizer G x = stabilizer G y := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hi
  refine rigidity hX hY (fun i => f (a i)) (fun j => f (b j))
    (by rw [← map_sum,ha,map_zero]) (by rw [← map_sum,hb,map_zero]) ⟨i,hf⟩ (fun g => ?_)
  obtain ⟨f',ha',hb'⟩ := hs f g
  have h := he f f'
  simp_rw [ha',hb'] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card I : ℚ) ≠ 0)
  rw [← fixed_dot δ (fun i => f (a i)) (fun i => f (a (g • i))) (fun j x => congrArg f (fa j x)),
      ← fixed_dot δ (fun j => f (b j)) (fun j => f (b (g • j))) (fun j y => congrArg f (fb j y))]
  exact h

end TruthMines.Results.UnitLengths
