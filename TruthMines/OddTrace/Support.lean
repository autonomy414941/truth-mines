module

public import TruthMines.OddTrace.Equations
public import TruthMines.OddTrace.Prime
public import TruthMines.OddTrace.Transpose

/-!
# The exact coefficients of the geometric generic fiber

Incidence describes the whole prime cycle: as the source varies
over the generic points, the multiplicity function is the two-point
correspondence, independently of the original incident pair.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial Branch Cover AlgebraicGeometry
open scoped Classical

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [CharZero F] [CharZero L] {P : k[X]} {j l r ζ : k} {s : F}
  {a a' : Point P j s L} {b : Point P l s L}

theorem support (hs : Transcendental k s) (hj : j^2 = 1) (hl : l^2 = 1)
    (hv : (aeval s P)^2 ≠ 4) (hr : r^5 = 1) (hn : r ≠ r⁻¹)
    (ha : Transcendental F a.x) (ha' : Transcendental F a'.x)
    (h : Incident (algebraMap k L r) a b) (b' : Point P l s L) :
    cycle a b (genericPoint a' b') = if Incident (algebraMap k L r) a' b' then 1 else 0 := by
  split_ifs with h'
  · have he : genericPoint a b = genericPoint a' b' :=
      unique_prime hs hj hl hv hr hn ha ha' h h'
    rw [← he,multiplicity]
  · have he : genericPoint a' b' ≠ genericPoint a b := by
      intro e
      apply h'
      exact incident_of_le a b h (le_of_eq (show prime a b = prime a' b' from e.symm))
    simp [cycle,he]

theorem support_link [IsAlgClosed L] [CharZero k]
    (hs : Transcendental k s) (hj : j^2 = 1) (hl : l^2 = 1) (hv : (aeval s P)^2 ≠ 4)
    (hζ : IsPrimitiveRoot ζ 5) {i : ℤ} (hi : ¬ (5:ℤ) ∣ 2*i)
    (ha : Transcendental F a.x) (ha' : Transcendental F a'.x)
    (h : Incident ((algebraMap k L ζ)^i) a b) (b' : Point P l s L) :
    cycle a b (genericPoint a' b') =
      link (hζ.map_of_injective (algebraMap k L).injective)
        (algebraMap F L (aeval s P)) (mapped_square (mapped_square hj))
        (mapped_square (mapped_square hl)) i (pt a') b' := by
  rw [link_coeff _ _ _ hi,← map_zpow₀]
  exact support hs hj hl hv (fifth_power hζ i) (distinct hζ hi) ha ha'
    (by rwa [map_zpow₀]) b'

end Graph

end Twist

end

end TruthMines.OddTrace
