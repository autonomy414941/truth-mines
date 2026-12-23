module

public import TruthMines.OddTrace.Stages
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Coordinate ring of the double plane over the constant field

The coordinate ring is quadratic over the polynomial ring in the
base and the abscissa. At an independent pair, the evaluation of
that polynomial ring embeds in the field of the abscissa.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial IntermediateField Branch

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L]

abbrev Plane (k : Type*) [Field k] := Polynomial (Polynomial k)

def divisor (P : k[X]) (σ : k) : Plane k :=
  (X + C (C (2*σ))) * (X^5 - 5*X^3 + 5*X + C P)

abbrev CoordinateRing (P : k[X]) (σ : k) := QuadraticAlgebra (Plane k) (divisor P σ) 0

def plane (s : F) (x : L) : Plane k →+* F⟮x⟯ :=
  (aeval (AdjoinSimple.gen F x)).toRingHom.comp (mapRingHom (aeval (R := k) s).toRingHom)

theorem plane_injective {s : F} {x : L} (hs : Transcendental k s) (hx : Transcendental F x) :
    Function.Injective (plane (k := k) s x) := by
  have hg : Transcendental F (AdjoinSimple.gen F x) := by
    rw [← transcendental_algebraMap_iff (algebraMap F⟮x⟯ L).injective,
      AdjoinSimple.algebraMap_gen]
    exact hx
  exact (transcendental_iff_injective.mp hg).comp
    (Polynomial.map_injective (f := (aeval (R := k) s).toRingHom)
      (transcendental_iff_injective.mp hs))

theorem plane_C (s : F) (x : L) (P : k[X]) :
    plane s x (C P) = algebraMap F F⟮x⟯ (aeval s P) := by
  simp [plane]

theorem plane_X (s : F) (x : L) : plane (k := k) s x X = AdjoinSimple.gen F x := by
  simp [plane]

theorem plane_divisor (s : F) (x : L) (P : k[X]) (σ : k) :
    plane s x (divisor P σ) =
      aeval (AdjoinSimple.gen F x) (branch (aeval s P) (algebraMap k F σ)) := by
  simp [divisor,branch,phi,plane_C,plane_X,map_ofNat]

theorem plane_value (s : F) (x : L) (P : k[X]) (σ : k) :
    algebraMap F⟮x⟯ L (plane s x (divisor P σ)) =
      (x + 2*algebraMap F L (algebraMap k F σ)) *
        (dickson x + algebraMap F L (aeval s P)) := by
  rw [plane_divisor,← aeval_algebraMap_apply]
  simp [branch,phi,dickson,map_ofNat]

end Graph

end Twist

end

end TruthMines.OddTrace
