module

public import TruthMines.OddTrace.AtRoot
public import TruthMines.OddTrace.PolynomialPlane
public import TruthMines.OddTrace.Projection

/-!
# The two projections go to the generic points of the double planes

At a transcendental value of the parameter and a transcendental
abscissa over its field, the full affine coordinate ring injects.
We give generators of its image to identify the fields in the
calculation of the degrees.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial IntermediateField Branch

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

abbrev Point (P : k[X]) (σ : k) (s : F) (L : Type*) [Field L] [Algebra F L] :=
  Surface (algebraMap F L (aeval s P)) (algebraMap F L (algebraMap k F σ))

variable {P : k[X]} {σ : k} {s : F}

omit [Algebra k L] [IsScalarTower k F L] in
theorem root_relation (a : Point P σ s L) :
    a.y^2 = algebraMap F⟮a.x⟯ L (plane s a.x (divisor P σ)) := by
  rw [plane_value]
  exact a.eqn

def value (a : Point P σ s L) : CoordinateRing P σ →ₐ[k] L where
  toRingHom := extend (plane s a.x) (root_relation a)
  commutes' t := by
    change extend _ (root_relation a) ⟨C (C t),0⟩ = _
    rw [extend_apply]
    change algebraMap F⟮a.x⟯ L (plane s a.x (C (C t))) + algebraMap F⟮a.x⟯ L
      (plane (k := k) s a.x 0) * a.y = _
    rw [plane_C,map_zero,map_zero,zero_mul,add_zero,aeval_C,
      ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

theorem formula (a : Point P σ s L) (z : CoordinateRing P σ) :
    value a z = algebraMap F⟮a.x⟯ L (plane s a.x z.re) +
      algebraMap F⟮a.x⟯ L (plane s a.x z.im)*a.y :=
  extend_apply (root_relation a) z

theorem values (a : Point P σ s L) :
    value a ⟨C X,0⟩ = algebraMap F L s ∧ value a ⟨X,0⟩ = a.x ∧
    value a ⟨0,1⟩ = a.y := by
  simp [formula,plane_C,plane_X]

theorem injective [CharZero F] (ht : Transcendental k s)
    (hs : σ^2 = 1) (hg : (aeval s P)^2 ≠ 4)
    (a : Point P σ s L) (hx : Transcendental F a.x) :
    Function.Injective (value a) := by
  apply extend_injective (root_relation a) (plane_injective ht hx)
  rw [plane_divisor]
  apply eval_nonsquare hx
  apply branch_nonsquare (mapped_square hs)
  intro e
  apply hg
  rw [e,mul_pow,mapped_square hs]
  norm_num

theorem range_mem (a : Point P σ s L) (z : CoordinateRing P σ) :
    value a z ∈ sheet F a := by
  rw [formula]
  exact add_mem (IntermediateField.algebraMap_mem _ _)
    (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _))

end Graph

end Twist

end

end TruthMines.OddTrace
