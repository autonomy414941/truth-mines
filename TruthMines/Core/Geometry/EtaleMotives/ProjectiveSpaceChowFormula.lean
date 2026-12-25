/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveFlagGeneration

/-! # Integral Chow decomposition of projective space over a scheme

The degree-p coefficients belong to the distinct groups CH_(p-j)(X),
including negative grades, without a purity or smoothness assumption on X.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.StandardFlag
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  [AlgebraicGeometry.IsNoetherian X]
local instance noethGradedFlag (I : Type u) [Fintype I] :
    AlgebraicGeometry.IsNoetherian (over I k s) := noetherianOverField (overProjection I k s ≫ s)

/-- The coefficient of the unique relative j-plane has base dimension p-j. -/
abbrev Coefficients (n : ℕ) (p : ℤ) := (j : Fin (n+1)) → Base k s (p-(j.val : ℤ))

/-- The integral family of flag classes, using geometric closed pushforward
and flat pullback on every column, not a presentation by generators. -/
def gradedExpansion : (n : ℕ) → (p : ℤ) → Coefficients k s n p → Group k s n p
  | 0, p, a => flatAt k s 0 (p-(0 : Fin 1).val) p (by simp) (a 0)
  | n+1, p, a =>
    let low : Group k s (n+1) p := hyperplanePush (Index n) k s p (gradedExpansion n p (fun j ↦ a j.castSucc))
    low + flatAt k s (n+1) (p-(Fin.last (n+1)).val) p (by simp) (a (Fin.last (n+1)))

theorem expansion_at (n : ℕ) (a : Fin (n+1) → ∀ p, Base k s p) (p : ℤ) :
    Flag.expansion (flat k s) (closed k s) n a p =
      gradedExpansion k s n p (fun j ↦ a j (p-(j.val : ℤ))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (show Group k s (n+1) p from hyperplanePush (Index n) k s p (Flag.expansion (flat k s) (closed k s) n _ p)) + _ = _
    rw [ih]; rfl

theorem gradedExpansion_zero (n : ℕ) (p : ℤ) :
    gradedExpansion k s n p 0 = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    change (show Group k s (n+1) p from hyperplanePush (Index n) k s p (gradedExpansion k s n p 0)) + _ = 0
    rw [ih,map_zero]; exact zero_add _ |>.trans (map_zero _)

theorem gradedExpansion_add (n : ℕ) (p : ℤ) (a b : Coefficients k s n p) :
    gradedExpansion k s n p (a+b) = gradedExpansion k s n p a + gradedExpansion k s n p b := by
  induction n with
  | zero => exact map_add _ _ _
  | succ n ih =>
    simp only [gradedExpansion,Pi.add_apply]
    rw [show gradedExpansion k s n p (fun j ↦ a j.castSucc + b j.castSucc) =
      gradedExpansion k s n p (fun j ↦ a j.castSucc) + gradedExpansion k s n p (fun j ↦ b j.castSucc) from ih _ _]
    rw [map_add,map_add]; abel

/-- Stacks 42.36.2 in each integral dimension for the free bundle of
rank n+1: coordinates use its nested linear subspaces in true relative Proj. -/
def chowEquiv [IsSeparated s] (n : ℕ) (p : ℤ) : Coefficients k s n p ≃+ Group k s n p := by
  classical
  let E : Coefficients k s n p →+ Group k s n p :=
    ⟨⟨gradedExpansion k s n p,gradedExpansion_zero k s n p⟩,gradedExpansion_add k s n p⟩
  apply AddEquiv.ofBijective E
  constructor
  · intro a b e
    let lift (a : Coefficients k s n p) (j : Fin (n+1)) : ∀ q, Base k s q := Pi.single (p-(j.val : ℤ)) (a j)
    have H : Flag.expansion (flat k s) (closed k s) n (lift a) = Flag.expansion (flat k s) (closed k s) n (lift b) := by
      funext t
      rw [expansion_at,expansion_at]
      by_cases ht : t=p
      · subst t; change gradedExpansion k s n p a = gradedExpansion k s n p b at e
        simpa only [lift,Pi.single_eq_same] using e
      · have off (c : Coefficients k s n p) : (fun j : Fin (n+1) ↦ lift c j (t-(j.val : ℤ))) = 0 := by
          funext j; exact Pi.single_eq_of_ne (by omega) _
        rw [off,off]
    have h := (familyExpansion_bijective k s n).1 H
    funext j
    have e' := congrFun (congrFun h j) (p-(j.val : ℤ))
    simpa only [lift,Pi.single_eq_same] using e'
  · intro z
    obtain ⟨a,h⟩ := (familyExpansion_bijective k s n).2 (Pi.single p z)
    refine ⟨fun j ↦ a j (p-(j.val : ℤ)),?_⟩
    change gradedExpansion k s n p (fun j ↦ a j (p-(j.val : ℤ))) = z
    simpa only [expansion_at,Pi.single_eq_same] using congrFun h p

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.StandardFlag
