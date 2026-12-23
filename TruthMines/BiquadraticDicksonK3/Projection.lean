module

public import TruthMines.BiquadraticDicksonK3.Diagonal
public import TruthMines.BiquadraticDicksonK3.Recover
public import TruthMines.BiquadraticDicksonK3.Quartics
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum

/-!
# Degree 1280

Over the rational plane one tower has degrees 2 and the degree of
the required projection. The other tower has degrees 16, 2 and 80.
All the computations are in the actual function fields.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem deck_card [IsAlgClosed K] : Nat.card (Deck K) = 80 := by
  obtain ⟨_, ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 8
  obtain ⟨_, hb⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 10
  rw [Deck, Nat.card_prod, ha.card_rootsOfUnity, hb.card_rootsOfUnity]

namespace Parameters

variable [IsAlgClosed K] (p : Parameters K)

theorem middle_degree : fieldDegree p.middleMap = 80 := by
  obtain ⟨hp, hb⟩ := p.middle_bound
  apply Nat.le_antisymm hb
  have h := card_le_fieldDegree p.middleMap hp
    (fun g => (p.rotation g g).toRingHom) p.diagonal_fixes p.diagonal_injective
  rwa [deck_card] at h

theorem ratio_degree : fieldDegree p.ratioMap.hom = 160 := by
  have d : fieldDegree p.baseIntoMiddle = 2 := by
    rw [baseIntoMiddle, fieldDegree_root, discriminantPolynomial, natDegree_X_pow_sub_C]
  rw [← middle_comp, ← fieldDegree_mul, d, middle_degree]

theorem projection_degree : fieldDegree p.projection.hom = 1280 := by
  have d : fieldDegree (Plane.includeBase p.b p.c) = 2 := by
    rw [Plane.includeBase, fieldDegree_root, doublePolynomial, natDegree_X_pow_sub_C]
  have eq := congrArg fieldDegree (Base.tower K p)
  rw [← fieldDegree_mul, ← fieldDegree_mul, Base.folding_degree, d, p.ratio_degree] at eq
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide) eq

theorem projection_finite :
    let _ := p.projection.hom.toAlgebra
    FiniteDimensional (Plane p.b p.c) p.Product := by
  let _ := p.projection.hom.toAlgebra
  apply Module.finite_of_finrank_pos
  change 0 < fieldDegree p.projection.hom
  rw [p.projection_degree]
  decide

end Parameters


end TruthMines.BiquadraticDicksonK3
